"""Generate a Lean certificate for contrib.zf.nat, fun, dsum and choice."""

from pathlib import Path
import sys
import re

import kdrag as kd
import kdrag.zf as zf
from kdrag.contrib.zf import nat, fun, dsum, choice
from kdrag.contrib import certificate as cert


class ZFPrinter(cert.Printer):
    def name(self, decl):
        if decl not in self.names:
            n = str(decl.name()).split(".")[-1]
            self.names[decl] = {
                "∈": "mem",
                "∅": "empty",
                "ZFSet": "U",
                "sub": "diff",
                "le": "sub",
                "zero": "zeroSet",
                "union": "joinSet",
                "omega": "om",
            }.get(n, n)
            if decl.eq(nat.inf_set.decl()):
                self.names[decl] = "infSet"
            name = self.names[decl]
            if (
                not re.fullmatch("[a-zA-Z][a-zA-Z0-9_]*", name)
                or list(self.names.values()).count(name) != 1
            ):
                raise ValueError("Unsafe or ambiguous Lean name", name)
        return self.names[decl]


def render(module):
    """The conclusions come from Python. Only proof bodies are handwritten."""
    pr = ZFPrinter()
    axs = dict(
        ext=zf.ext_ax,
        emp=zf.elem_emp,
        pairAx=zf.elem_upair,
        sepAx=zf.elem_sep,
        unionAx=zf.bigunion_ax,
    )
    if module is nat:
        # omega is defined using this specific witness of infinity.
        cert._witnesses(pr, [(nat.inf_set_inductive.reason[1], "obtain")])
        axs["infinity"] = nat.infinity_ax
        name = "zfNat"
    else:
        axs["powAx"] = zf.elem_pow
        name = "zfFunctions"
    hyps = [pr.expr(p.thm) for p in axs.values()]
    results = {
        n: pr.expr(p.thm)
        for n, p in vars(module).items()
        if isinstance(p, kd.Proof) and p is not nat.infinity_ax
    }
    if module is fun:
        results["elem_osum_set"] = pr.expr(dsum.elem_osum_set.thm)
        # Only this last conjunct may assume the set-theoretic choice axiom.
        results["exists_choice_on"] = pr.expr(
            kd.smt.Implies(choice.choice_ax.thm, choice.exists_choice_on.thm)
        )
    statement = f"theorem {name}\n    " + "\n    ".join(pr.params) + " :\n"
    statement += "".join(f"    let {k} : {v}\n" for k, v in pr.lets.items())
    statement += "".join(f"    {h} →\n" for h in hyps)
    statement += "    " + " ∧\n    ".join(results.values())
    proof = "  intro " + " ".join([*pr.lets, *axs]) + "\n"
    if module is fun:
        proof += helpers
    for n, g in results.items():
        proof += (
            f"  have {n} : {g} := by\n    " + proofs[n].replace("\n", "\n    ") + "\n"
        )
    proof += "  exact ⟨" + ", ".join(results) + "⟩\n"
    return name, statement + " := by\n", proof


def project(directory):
    challenge = solution = (
        "open Classical\nset_option autoImplicit false\nset_option maxHeartbeats 1000000\n"
    )
    names = []
    for module in [nat, fun]:
        name, statement, proof = render(module)
        names.append(name)
        challenge += "\n" + statement + "  sorry\n"
        solution += "\n" + statement + proof
    return cert._write_project(directory, names, challenge, solution)


proofs = {
    "elem_succ": """intro x y
rw [show succ y = bigunion (upair y (upair y y)) from rfl, unionAx]
simp only [pairAx]
constructor
· rintro ⟨a, rfl | rfl, h⟩
  · exact .inl h
  · exact .inr (((pairAx _ _ _).mp h).elim id id)
· rintro (h | rfl)
  · exact ⟨y, .inl rfl, h⟩
  · exact ⟨upair x x, .inr rfl, (pairAx _ _ _).mpr (.inl rfl)⟩""",
    "elem_succ_self": "exact fun x => (elem_succ x x).mpr (.inr rfl)",
    "le_succ": "exact fun a x h => (elem_succ x a).mpr (.inl h)",
    "succ_ne_zero": "exact fun a e => (emp a).mp (e ▸ elem_succ_self a : mem a zeroSet)",
    "inf_set_inductive": "exact Classical.epsilon_spec infinity",
    "elem_omega": """intro x
exact ⟨fun h => (sepAx _ _ _).mpr ⟨h, h infSet inf_set_inductive⟩,
  fun h => ((sepAx _ _ _).mp h).1⟩""",
    "omega_inductive": """constructor
· exact (elem_omega _).mp fun _ h => h.1
· exact fun x hx => (elem_omega _).mp fun A h => h.2 x ((elem_omega x).mpr hx A h)""",
    "omega_zero": "exact omega_inductive.1",
    "omega_succ": "exact omega_inductive.2",
    "omega_le_of_inductive": "exact fun A h x hx => (elem_omega x).mpr hx A h",
    "eq_omega_of_inductive": """intro A h z s
exact (ext _ _).mpr fun x => ⟨h x, omega_le_of_inductive A ⟨z,s⟩ x⟩""",
    "omega_induction": """intro P z s x hx
have e : sep om P = om := eq_omega_of_inductive _
  (fun y hy => ((sepAx P om y).mp hy).2)
  ((sepAx P om _).mpr ⟨z,omega_zero⟩)
  (fun y hy => by
    obtain ⟨py, oy⟩ := (sepAx P om y).mp hy
    exact (sepAx P om _).mpr ⟨s y oy py, omega_succ y oy⟩)
exact ((sepAx P om x).mp (e.symm ▸ hx : mem x (sep om P))).1""",
    "omega_induction_at": "exact fun P x h => omega_induction P h.1 h.2.1 x h.2.2",
    "is_transitive_succ": """intro A h x hx
rcases (elem_succ _ _).mp hx with e | rfl
· exact fun y hy => le_succ A y (h x e y hy)
· exact le_succ x""",
    "nat_is_transitive": "exact omega_induction is_transitive (fun x h => False.elim ((emp x).mp h)) (fun x _ => is_transitive_succ x)",
    "nat_not_le_of_elem": """apply omega_induction (fun n => ∀ x, mem x n → ¬ sub n x)
· exact fun x h => False.elim ((emp x).mp h)
· intro k _ ih x hx le
  have hk := le k (elem_succ_self k)
  rcases (elem_succ _ _).mp hx with e | rfl
  · exact ih x e (fun y hy => le y (le_succ k y hy))
  · exact ih x hk (fun _ h => h)""",
    "nat_not_elem_self": "exact fun n h e => nat_not_le_of_elem n h n e (fun _ h => h)",
    "succ_ne_self": "intro n h e; have a := elem_succ_self n; rw [e] at a; exact nat_not_elem_self n h a",
    "succ_inj": """intro n m hn hm
refine ⟨fun e => ?_, congrArg succ⟩
have h := elem_succ_self n
rw [e, elem_succ] at h
have g := elem_succ_self m
rw [← e, elem_succ] at g
exact h.elim (fun a => g.elim (fun b => False.elim
  (nat_not_elem_self n hn (nat_is_transitive n hn m b n a))) Eq.symm) id""",
    "exists_eq_succ_of_ne_zero": """apply omega_induction (fun n => n ≠ zeroSet → ∃ m, mem m om ∧ n = succ m)
· exact fun h => False.elim (h rfl)
· exact fun k hk _ _ => ⟨k,hk,rfl⟩""",
    "omega_is_transitive": """apply omega_induction (fun n => sub n om)
· exact fun x h => False.elim ((emp x).mp h)
· intro k hk ih x hx
  exact ((elem_succ x k).mp hx).elim (ih x) (fun e => e.symm ▸ hk)""",
    "zero_ne_one": "exact Ne.symm (succ_ne_zero zeroSet)",
    "elem_one": "intro x; rw [elem_succ]; exact or_iff_right (fun h => (emp x).mp h)",
    "elem_two": "intro x; rw [elem_succ, elem_one]",
}
helpers = """  have single (x y : U) : mem x (sing y) ↔ x = y := by
    simp only [sing, pairAx, or_self]
  have unionMem (x A B : U) : mem x (joinSet A B) ↔ mem x A ∨ mem x B := by
    simp only [joinSet, unionAx, pairAx]
    constructor
    · rintro ⟨a, rfl | rfl, h⟩ <;> first | exact .inl h | exact .inr h
    · rintro (h | h)
      · exact ⟨A,.inl rfl,h⟩
      · exact ⟨B,.inr rfl,h⟩
  have unordered (a b c d : U) (h : upair a b = upair c d) :
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    have ha := pairAx a b a
    have hb := pairAx a b b
    have hc := pairAx c d c
    have hd := pairAx c d d
    have h1 := pairAx c d a
    have h2 := pairAx c d b
    have h3 := pairAx a b c
    have h4 := pairAx a b d
    clear ext emp pairAx sepAx unionAx powAx single unionMem
    grind
  have inj (a b c d : U) (h : pair a b = pair c d) : a = c ∧ b = d := by
    rcases unordered (sing a) _ (sing c) _ h with ⟨u,v⟩ | ⟨u,v⟩
    · have i := unordered a a c c u
      have j := unordered a b c d v
      clear ext emp pairAx sepAx unionAx powAx single unionMem
      grind
    · have i := unordered a a c d u
      have j := unordered a b c c v
      clear ext emp pairAx sepAx unionAx powAx single unionMem
      grind
  have unpack (A B p : U) (h : mem p (prod A B)) :
      ∃ x y, (mem x A ∧ mem y B) ∧ p = pair x y := by
    simp only [prod, sepAx] at h
    exact h.1
"""
proofs.update(
    {
        "elem_sub": "intros; simp only [diff, sepAx, and_comm]",
        "bigunion_sing": """intro y
apply (ext _ _).mpr
intro x
simp only [unionAx, single, exists_eq_left]""",
        "pair_elem_prod": """intro x y A B
constructor
· intro h
  obtain ⟨a,b,hab,e⟩ := unpack A B _ h
  obtain ⟨rfl,rfl⟩ := inj x y a b e
  exact hab
· rintro ⟨hx,hy⟩
  simp only [prod,sepAx]
  refine ⟨⟨x,y,⟨hx,hy⟩,rfl⟩, (powAx _ _).mpr ?_⟩
  intro p hp
  apply (powAx _ _).mpr
  intro z hz
  apply (unionMem _ _ _).mpr
  rcases (pairAx (sing x) (upair x y) p).mp hp with rfl | rfl
  · exact .inl (((single z x).mp hz).symm ▸ hx)
  · rcases (pairAx x y z).mp hz with rfl | rfl
    · exact .inl hx
    · exact .inr hy""",
        "elem_sinter": """intro A x ne
simp only [sinter, sepAx, unionAx]
refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
apply Classical.byContradiction
intro e
apply ne
apply (ext _ _).mpr
intro y
rw [emp]
exact iff_false_intro fun hy => e ⟨y,hy,h y hy⟩""",
        "elem_ran_of_pair_elem": """intro x y f h
simp only [ran,sepAx,unionAx]
exact ⟨⟨x,h⟩, upair x y, ⟨pair x y,h,(pairAx _ _ _).mpr (.inr rfl)⟩,
  (pairAx _ _ _).mpr (.inr rfl)⟩""",
        "app_eq_of_pair_elem": """intro f X Y x y h e
have eq : sep (ran f) (fun z => mem (pair x z) f) = sing y := by
  apply (ext _ _).mpr
  intro z
  rw [sepAx,single]
  exact ⟨fun hz => h.2.2 x z y hz.1 e, fun eq => eq.symm ▸ ⟨e,elem_ran_of_pair_elem x y f e⟩⟩
simp only [app, eq, bigunion_sing]""",
        "pair_app_elem": """intro f X Y x h hx
obtain ⟨y,e⟩ := h.2.1 x hx
rw [app_eq_of_pair_elem f X Y x y h e]
exact e""",
        "app_elem": """intro f X Y x h hx
exact ((pair_elem_prod _ _ X Y).mp (h.1 _ (pair_app_elem f X Y x h hx))).2""",
        "bij_on_of_inverse": """intro F G X Y f g l r
refine ⟨f, ?_, fun y hy => ⟨G y,g y hy,r y hy⟩⟩
intro x y hx hy e
exact (l x hx).symm.trans ((congrArg G e).trans (l y hy))""",
        "pfst_pair": """intro x y
have e : sinter (pair x y) = sing x := by
  apply (ext _ _).mpr
  intro z
  have a : mem (sing x) (pair x y) := (pairAx _ _ _).mpr (.inl rfl)
  have ne : pair x y ≠ empty := fun eq => (emp _).mp (eq ▸ a)
  rw [← elem_sinter _ _ ne]
  refine ⟨fun h => h _ a, fun h B hb => ?_⟩
  rcases (pairAx (sing x) (upair x y) B).mp hb with rfl | rfl
  · exact h
  · exact (pairAx _ _ _).mpr (.inl ((single _ _).mp h))
simp only [pfst, e, bigunion_sing]""",
        "psnd_pair": """intro x y
have e : sep (bigunion (pair x y)) (fun z => pair x y = pair x z) = sing y := by
  apply (ext _ _).mpr
  intro z
  rw [sepAx, single]
  refine ⟨fun h => (inj _ _ _ _ h.1).2.symm, ?_⟩
  rintro rfl
  exact ⟨rfl, (unionAx _ _).mpr ⟨upair x z, (pairAx _ _ _).mpr (.inr rfl),
    (pairAx _ _ _).mpr (.inr rfl)⟩⟩
simp only [psnd, pfst_pair, e, bigunion_sing]""",
        "pair_elem_graph": "intros; simp only [graph, sepAx, pair_elem_prod, pfst_pair, psnd_pair, and_assoc, and_comm]",
        "is_func_graph": """intro F A B h
refine ⟨?_,fun x hx => ⟨F x,(pair_elem_graph _ _ _ _ _).mpr ⟨hx,h x hx,rfl⟩⟩,?_⟩
· intro p hp
  simp only [graph, sepAx] at hp
  exact hp.2
· intro x y z hy hz
  rw [pair_elem_graph] at hy hz
  exact hy.2.2.trans hz.2.2.symm""",
        "app_graph": """intro F A B x h hx
exact app_eq_of_pair_elem _ A B x _ (is_func_graph _ _ _ h)
  ((pair_elem_graph _ _ _ _ _).mpr ⟨hx,h x hx,rfl⟩)""",
        "eq_graph": """intro f F X Y h e
apply (ext _ _).mpr
intro p
constructor
· intro hp
  obtain ⟨x,y,⟨hx,hy⟩,rfl⟩ := unpack X Y p (h.1 p hp)
  exact (pair_elem_graph _ _ _ _ _).mpr ⟨hx,hy,(app_eq_of_pair_elem _ _ _ _ _ h hp).symm.trans (e x hx)⟩
· intro hp
  have hm := hp
  simp only [graph,sepAx] at hm
  obtain ⟨x,y,⟨hx,_⟩,rfl⟩ := unpack X Y p hm.2
  rw [pair_elem_graph] at hp
  rw [hp.2.2, ← e x hx]
  exact pair_app_elem _ _ _ _ h hx""",
        "elem_prod_iff": """intro A B p
constructor
· intro hp
  obtain ⟨x,y,h,rfl⟩ := unpack A B p hp
  rw [pfst_pair,psnd_pair]
  exact ⟨h.1,h.2,rfl⟩
· rintro ⟨hx,hy,e⟩
  exact e.symm ▸ (pair_elem_prod _ _ _ _).mpr ⟨hx,hy⟩""",
        "elem_osum_set": """intro A B p
have tag (X t : U) : mem p (prod X (sing t)) ↔ mem (pfst p) X ∧ p = pair (pfst p) t := by
  rw [elem_prod_iff,single]
  constructor
  · rintro ⟨hx,rfl,e⟩
    exact ⟨hx,e⟩
  · rintro ⟨hx,e⟩
    have eq := congrArg psnd e
    rw [psnd_pair] at eq
    exact ⟨hx,eq,eq.symm ▸ e⟩
simp only [osum_set, unionMem, tag]""",
        "exists_choice_on": """intro choice X
let C := diff (pow X) (sing empty)
have e (A : U) : mem A C ↔ sub A X ∧ A ≠ empty := by
  simp only [C, elem_sub, powAx, single, ne_eq]
obtain ⟨f,_,h⟩ := choice C (fun he => ((e _).mp he).2 rfl)
exact ⟨f,fun A l ne => h A ((e _).mpr ⟨l,ne⟩)⟩""",
    }
)
if __name__ == "__main__":
    project(Path(sys.argv[1]))
