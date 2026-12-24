module
public import DCH.Unified.Merger.DisjointCoreCreate.RayStream
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit.Retain
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open CertRefine PerturbCmp MergerBands SymbolicCreate
open FingerTree24Mut (Step)
open scoped Classical
open MergerInit.Machine MergerInit.Ray MergerBands.Gaps
open Selection (Previous Bounds Owned col_mono)
structure Book where
  C : Caches
  ms : List Marker

def Crossings (gs : List SymGap) :=
  ∀ g ∈ gs, ∀ p, g.lo ≠ .point p ∧ g.hi ≠ .point p

def Col (B : Book) (h : Rows 10) (w : Word) (z : SymX) :=
  column h w z ∧ ∀ p, z = .point p → ∃ m ∈ B.ms, m.origin = z ∧ Saved B.C h w m

inductive Entries (B : Book) (h : Rows 10) : Word → List Exit → Word → Prop
  | nil (w) : Entries B h w [] w
  | cons {i r x y xs w} (lk : h.lookup i = some r) (p : Col B h (r 0) x)
      (rest : Entries B h (.ptr i) xs w) : Entries B h (r 2) ((x,y)::xs) w

inductive Records (B : Book) (h : Rows 10) : Word → List Band → Prop
  | nil : Records B h .nil []
  | snoc {i r lo hi xs bs} (lk : h.lookup i = some r)
      (p : Col B h (r 0) lo) (q : Col B h (r 1) hi)
      (items : Entries B h .nil xs (r 3)) (prev : Records B h (r 2) bs) :
      Records B h (.ptr i) (bs ++ [⟨lo,hi,xs⟩])

variable {B : Book} {f h k : Rows 10} {w p : Word} {xs : List Exit}

theorem Col.mono {z} (a : Col B h w z) (inc : HeapSub h k) : Col B k w z := by
  refine ⟨col_mono a.1 inc,fun p e => ?_⟩
  obtain ⟨m,u,v,r⟩ := a.2 p e
  exact ⟨_,u,v,r.mono inc⟩

theorem Entries.mono (a : Entries B h p xs w) (inc : HeapSub h k) : Entries B k p xs w := by
  induction a with
  | nil => exact .nil _
  | cons l c _ ih => exact .cons (inc _ _ l) (c.mono inc) ih

theorem Records.mono {bs} (a : Records B h w bs) (inc : HeapSub h k) : Records B k w bs := by
  induction a with
  | nil => exact .nil
  | snoc l x y e _ ih => exact .snoc (inc _ _ l) (x.mono inc) (y.mono inc) (e.mono inc) ih

theorem append_entry {i : ℕ} {r : Row} {x y : SymX}
    (a : Entries B h p xs w) (lk : h.lookup i = some r)
    (l : Col B h (r 0) x) (e : r 2 = w) : Entries B h p (xs ++ [(x,y)]) (.ptr i) := by
  induction a with
  | nil => rw [← e];exact .cons lk l (.nil _)
  | cons z c _ ih => exact .cons z c (ih e)

structure Built (B : Book) (f : Rows 10) (s : Mem) (bs : List Band) (xs : List Exit) : Prop where
  mem : Owned f s.heap (s.reg 10) (s.reg 12)
  rows : Records B s.heap (s.reg 10) bs
  entries : Entries B s.heap .nil xs (s.reg 11)
  nil : s.reg 8 = .nil
  lt : s.reg 14 = Machine.value .lt

structure Ready (B : Book) (f : Rows 10) (s : Mem) (gs : List SymGap) (ms : List Marker)
    (prev : Option SymX) (bs : List Band) (xs : List Exit) : Prop extends Built B f s bs xs where
  bounds : Bounds f (s.reg 1) gs
  stream : Stream B.C f (s.reg 0) ms
  last : Previous f (s.reg 2) prev
  sub : greedy prev ms ⊆ B.ms
  gates : Crossings gs

theorem Built.keep {s t : Mem} {bs xs} (a : Built B f s bs xs) (eq : t.heap = s.heap)
    (save : ∀ i ∈ ([8,10,11,12,14] : List (Fin 16)), t.reg i = s.reg i) : Built B f t bs xs := by
  constructor
  · rw [eq,save 10 (by decide),save 12 (by decide)];exact a.mem
  · rw [eq,save 10 (by decide)];exact a.rows
  · rw [eq,save 11 (by decide)];exact a.entries
  · exact (save 8 (by decide)).trans a.nil
  exact (save 14 (by decide)).trans a.lt

end DCH.Unified.Merger.MergerInit.Retain
