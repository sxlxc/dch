module

public import DCH.Unified.Merger.MergerInit.Connect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

/-- Exact ordered decomposition into independently releasable lists. -/
inductive Piles (base : Rows 10) : Rows 10 → List (Word × Fin 10) → Prop
  | nil : Piles base base []
  | cons {h g w f xs} (sep : g.Disjoint h) (rows : Selection.ListHeap f g w)
      (rest : Piles base h xs) : Piles base (g ∪ h) ((w,f)::xs)

namespace Piles
variable {a b h : Rows 10} {xs ys : List (Word × Fin 10)}

theorem inc (p : Piles a b xs) : HeapSub a b := by
  induction p with
  | nil => exact fun _ _ => id
  | cons d _ _ ih => exact fun _ _ l => under d (ih _ _ l)

theorem append (x : Piles b h xs) (y : Piles a b ys) : Piles a h (xs ++ ys) := by
  induction x with
  | nil => exact y
  | cons d l _ ih => exact .cons d l ih

theorem split (x : Piles a b xs) : ∃ g, b = g ∪ a ∧ g.Disjoint a ∧ Piles ∅ g xs := by
  induction x with
  | nil => exact ⟨∅,by simp,fun _ m _ => Finmap.notMem_empty m,.nil⟩
  | @cons h f w k xs sep list _ ih =>
    obtain ⟨g,rfl,d,p⟩ := ih
    rw [rows_disjoint_union_right] at sep
    exact ⟨f ∪ g,(rows_union_assoc ..).symm,rows_disjoint_union_left.mpr ⟨sep.2,d⟩,
      .cons sep.1 list p⟩

theorem frame (x : Piles ∅ b xs) (d : b.Disjoint a) : Piles a (b ∪ a) xs := by
  generalize e : (∅ : Rows 10) = base at x
  induction x with
  | nil => subst base;rw [Finmap.empty_union];exact .nil
  | cons sep list _ ih =>
    rw [rows_disjoint_union_left] at d
    rw [rows_union_assoc]
    exact .cons (rows_disjoint_union_right.mpr ⟨sep,d.1⟩) list (ih d.2)

end Piles

abbrev Slots (n : ℕ) := List (Fin n × Fin 10)
def heads {n : ℕ} (r : Fin n → Word) (ls : Slots n) := ls.map fun x => (r x.1,x.2)

def leftSlots {n : ℕ} (m : ℕ) (ls : Slots n) : Slots (n+m) :=
  ls.map fun x => (Fin.castAdd m x.1,x.2)

def rightSlots {n : ℕ} (m : ℕ) (ls : Slots n) : Slots (m+n) :=
  ls.map fun x => (Banks.right m n x.1,x.2)

theorem heads_left {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10) (ls : Slots m) :
    heads (Banks.store a b h).reg (leftSlots n ls) = heads a ls := by
  simp [heads,leftSlots,List.map_map,Function.comp_def]

theorem heads_right {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10) (ls : Slots n) :
    heads (Banks.store a b h).reg (rightSlots m ls) = heads b ls := by
  simp [heads,rightSlots,List.map_map,Function.comp_def]

def boundsSlots : Slots width := [(Machine.low 1,2),(Machine.low 10,9)]
def candidatesSlots : Slots width := [(Machine.low 0,2),(Machine.low 9,9)]
def selectedSlots : Slots width := [(Machine.low 10,2),(Machine.low 12,9)]

theorem BandRows.piles {s : State} {h : Rows 10} {es : List Event} (x : BandRows s h es) :
    Piles h s.heap (heads s.reg boundsSlots) := by
  obtain ⟨g,st,out⟩ := x.parts
  obtain ⟨a,ids,e,d,k,n,_,path,_⟩ := st.rows
  obtain ⟨b,js,eq,sep,l,m,_,sp,_⟩ := out.rows
  change s.heap = b ∪ g at eq
  rw [eq]
  exact .cons sep ⟨js,l,m,sp⟩ (by rw [e];exact .cons d ⟨ids,k,n,path⟩ .nil)

theorem candidates_piles {s : State} {h : Rows 10} {ms : List Marker} (x : Sweep.Output h s.base ms) :
    Piles h s.heap (heads s.reg candidatesSlots) := by
  obtain ⟨a,g,e,da,dg,p,q⟩ := x.rows
  change s.heap = _ at e
  rw [e];exact .cons dg q (.cons da p .nil)

theorem selected_piles {s : State} {h : Rows 10}
    (x : Selection.Owned h s.heap (s.reg (Machine.low 10)) (s.reg (Machine.low 12))) :
    Piles h s.heap (heads s.reg selectedSlots) := by
  obtain ⟨b,m,e,d,k,p,q⟩ := x.parts
  rw [e,rows_union_assoc]
  rw [rows_disjoint_union_left] at k
  exact .cons (rows_disjoint_union_right.mpr ⟨d,k.1⟩) p (.cons k.2 q .nil)

end DCH.Unified.Merger.MergerInit
