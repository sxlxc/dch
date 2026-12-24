module

public import DCH.Unified.Merger.SiteWorklist.Query
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

variable {f g h a : Rows 10} {w : Word} {xs : List Site}

theorem WorklistRep.includes (rep : WorklistRep f w xs h) : Seed.Contains f h := by
  induction rep with
  | nil => exact fun _ _ lk => lk
  | @cons i x xs tree rest _ _ sep fresh ih =>
    intro j r lk
    have rd := ih j r lk
    have m := Finmap.mem_of_lookup_eq_some rd
    have ne : j ≠ i := fun e => fresh (Finmap.mem_union.mpr (.inr (e ▸ m)))
    rw [Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_union_right (fun b => sep j b m)]
    exact rd

theorem WorklistRep.sub (rep : WorklistRep f w xs h) {i : ℕ} (m : i ∈ f) : i ∈ h := by
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
  exact Finmap.mem_of_lookup_eq_some (rep.includes i r lk)

theorem WorklistRep.grow (rep : WorklistRep f w xs h) (d : a.Disjoint h) :
    WorklistRep (a ∪ f) w xs (a ∪ h) := by
  induction rep with
  | nil => exact .nil
  | @cons i x xs tree rest one _ sep fresh ih =>
    have n : i ∉ a := fun m => d i m (Finmap.mem_insert.mpr (.inl rfl))
    have ds : a.Disjoint (tree ∪ rest) :=
      fun j m u => d j m (Finmap.mem_insert.mpr (.inr u))
    obtain ⟨dt,dr⟩ := rows_disjoint_union_right.mp ds
    rw [rows_union_comm d,← rows_insert_union n,rows_union_comm (rows_disjoint_comm ds),
      ←rows_union_assoc,rows_union_comm dt,rows_union_assoc]
    exact .cons one (ih dr) (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dt,sep⟩)
      (by rw [←rows_union_assoc,rows_union_comm (rows_disjoint_comm dt),rows_union_assoc,
           Finmap.mem_union,not_or];exact ⟨n,fresh⟩)

theorem WorklistRep.addRow (rep : WorklistRep f w xs h) {i} (fresh : i ∉ h) (r : Row) :
    WorklistRep (f.insert i r) w xs (h.insert i r) := by
  have ds : ((∅ : Rows 10).insert i r).Disjoint h := by
    intro j m
    rcases Finmap.mem_insert.mp m with rfl|m
    · exact fresh
    exact (Finmap.notMem_empty m).elim
  have n : i ∉ f := fun m => fresh (rep.sub m)
  simpa only [← rows_insert_union fresh,← rows_insert_union n,Finmap.empty_union] using rep.grow ds

def weight (x : Site) := 1+x.inner.length
def mass (xs : List Site) := (xs.map weight).sum
def reserve (xs : List Site) := (xs.map Site.phi).sum

theorem Site.Owns.space {x : Site} (h : x.Owns a) :
    a.keys.card ≤ physSplitter.C * weight x := by
  unfold Site.Owns at h
  split at h
  · obtain ⟨_,r⟩ := h
    exact physSplitter.space r
  obtain ⟨_,r,_⟩ := h
  obtain ⟨ys,m,eq,_⟩ := r.unpack
  have len : ys.length = x.inner.length := Splitter.ClosedTree.size_eq eq
  have le := m.card_le
  rw [len] at le
  have := Nat.mul_le_mul_right (weight x) (show 1000 ≤ physSplitter.C from Splitter.Full.cap_min)
  unfold weight at *
  omega

theorem WorklistRep.space (rep : WorklistRep f w xs h) :
    h.keys.card ≤ f.keys.card + (physSplitter.C+1)*mass xs := by
  induction rep with
  | nil => simp [mass]
  | @cons i x xs tree rest one _ d fresh ih =>
    have := one.space
    rw [FingerTree24Mut.keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),
      rows_union_card d,show mass (x::xs) = weight x + mass xs from rfl,Nat.mul_add,
      Nat.add_mul _ _ (weight x)]
    unfold weight at *
    omega

structure Context (s : State) (x : SiteRow) : Prop where
  next : s.reg 32 = x.nextSite
  nil : s.reg 33 = .nil
  left : s.reg 35 = x.leftBound
  right : s.reg 36 = x.rightBound
  head : s.reg 37 = x.outerHead
  tail : s.reg 38 = x.outerTail
  polarity : s.reg 39 = Splitter.bitWord x.polarity

theorem Context.keep {s t : State} {x : SiteRow} (h : Context s x) (k : saved s t) :
    Context t x := by
  constructor <;> rw [k _ (by decide)]
  exacts [h.next,h.nil,h.left,h.right,h.head,h.tail,h.polarity]

end DCH.Unified.Merger.SiteWorklist
