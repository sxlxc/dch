module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Advance
import Mathlib.Tactic

/-! One record stores a pending sibling. It is released when the
active child finishes. The logical base excludes these records. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}

open TieBookWrapper (Row)
variable {ds : List Span} {ids : List ℕ} {frame : Heap} {inv : Bool}


def pointer : List ℕ → Word
  | [] => .nil
  | i::_ => .ptr i

def savedRow (xs : List Item) (d : Span) (ids : List ℕ) : TieBookWrapper.Row :=
  ![Exact.leaf xs d.lo,Exact.leaf xs d.hi,pointer ids,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def Cells (xs : List Item) (g : Heap) : List Span → List ℕ → Prop
  | [],[] => True
  | d::ds,i::ids => g.lookup i = some (savedRow xs d ids) ∧ Cells xs g ds ids
  | _,_ => False

theorem Cells.move (old : Cells xs g ds ids) (eq : ∀ i ∈ ids, h.lookup i = g.lookup i) :
    Cells xs h ds ids := by
  induction ds generalizing ids with
  | nil => cases ids <;> exact old
  | cons d ds ih =>
    cases ids with
    | nil => exact old
    | cons i ids =>
      exact ⟨(eq i List.mem_cons_self).trans old.1,ih old.2 (fun _ m => eq _ (.tail _ m))⟩

def Active (z : Aux) (xs : List Item) : List Span → Prop
  | [] => True
  | d::_ => Leads z xs d

def Managed (base g : Heap) (xs : List Item) (z : Aux) (ds : List Span) :=
  ∃ ids, Region g base ids ∧ z 3 = pointer ids ∧ Cells xs g ds.tail ids ∧ Active z xs ds

theorem Managed.single (lead : Leads z xs d) (nil : z 3 = .nil) :
    Managed base base xs z [d] :=
  ⟨[],⟨by simp,by simp,by simp,fun _ _ lk => lk⟩,nil,True.intro,lead⟩

theorem Managed.empty (st : Managed base g xs z []) : g = base := by
  obtain ⟨ids,live,_,cells,_⟩ := st
  cases ids with
  | cons => exact False.elim cells
  | nil =>
    apply Finmap.ext_lookup
    intro k
    by_cases mk : k ∈ base
    · exact (projected live _ mk).symm
    rw [Finmap.lookup_eq_none.mpr mk,Finmap.lookup_eq_none]
    simpa only [live.domain,List.not_mem_nil,false_or] using mk

structure Change (g h : Heap) (u v : Triple) (ids : List ℕ) : Prop where
  same : v.reg = u.reg
  rows : Region v.heap h ids
  eq : ∀ i ∈ ids, v.heap.lookup i = u.heap.lookup i
  size : h.keys.card ≤ g.keys.card + 1

def replace (u : Triple) (g : Heap) : Triple := ⟨u.reg,g⟩

theorem Change.insert (rows : Region u.heap g ids) (off : n ∉ u.heap) (r : TieBookWrapper.Row) :
    Change g (g.insert n r) u (replace u (u.heap.insert n r)) ids := by
  have ne : ∀ i ∈ ids, i ≠ n :=
    fun i m e => off (e ▸ (rows.domain _).mpr (.inl m))
  refine ⟨rfl,⟨rows.unique,?_,?_,?_⟩,fun i m => Finmap.lookup_insert_of_ne _ (ne i m),?_⟩
  · intro i m
    simp [ne i m,rows.free _ m]
  · intro i
    simp only [replace,Finmap.mem_insert,rows.domain]
    tauto
  · intro i r' rd
    by_cases e : i = n
    · subst i
      simpa only [replace,Finmap.lookup_insert] using rd
    simp only [replace,Finmap.lookup_insert_of_ne _ e] at rd ⊢
    exact rows.keep _ _ rd
  rw [FingerTree24Mut.keys_insert_eq]
  exact Finset.card_insert_le ..

theorem Change.erase (rows : Region u.heap g ids) (live : n ∈ g) :
    Change g (g.erase n) u (replace u (u.heap.erase n)) ids := by
  have ne : ∀ i ∈ ids, i ≠ n := fun i m e => rows.free i m (e.symm ▸ live)
  refine ⟨rfl,⟨rows.unique,?_,?_,?_⟩,fun i m => Finmap.lookup_erase_ne (ne i m),?_⟩
  · intro i m h
    exact rows.free _ m (Finmap.mem_erase.mp h).2
  · intro i
    simp only [replace,Finmap.mem_erase,rows.domain]
    exact ⟨fun ⟨e,m⟩ => m.imp_right (fun a => ⟨e,a⟩),
      fun m => m.elim (fun a => ⟨ne i a,.inl a⟩) (fun a => ⟨a.1,.inr a.2⟩)⟩
  · intro i r rd
    have off := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some rd)).1
    simp only [replace,Finmap.lookup_erase_ne off] at rd ⊢
    exact rows.keep _ _ rd
  apply le_trans _ (Nat.le_add_right ..)
  apply Finset.card_le_card
  intro i m
  exact Finmap.mem_keys.mpr (Finmap.mem_erase.mp (Finmap.mem_keys.mp m)).2

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
