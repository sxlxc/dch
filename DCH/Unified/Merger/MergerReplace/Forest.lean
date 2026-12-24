module

public import DCH.Unified.Merger.CertRefine
public import DCH.Unified.Merger.MergerBands
public import DCH.Unified.Merger.Splitter
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

def oracleCost := 2 * Color.clock + 1

/-- Each segment is a contiguous part of one tagged source. The physical
handle lives in a separate row, so its address survives changes of mode. -/
structure Segment where
  side : Bool
  points : List Point

def chain (side : Bool) (ss : List Segment) :=
  ss.flatMap fun z => if z.side = side then z.points else []

def mass (ss : List Segment) := (ss.map fun z => 1 + z.points.length).sum

/-- The mode, root, fingers and count occupy fields 2 through 6. -/
def descriptor (band : ℕ) (next mode root lo hi count : Word) : Row :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => .nil) 0 (.ptr band)) 1 next)
    2 mode) 3 root) 4 lo) 5 hi) 6 count

def Pointers (h : Rows 10) (allowed : Finset ℕ) :=
  ∀ i r, h.lookup i = some r → ∀ f : Fin 10, ∀ j, r f = .ptr j → j ∈ allowed

inductive Handle (base : Rows 10) (band : ℕ) (next : Word) (z : Segment) :
    Row → ℕ → Rows 10 → Prop
  | opened {w xs p h} (tree : OpenShape w xs p h)
      (data : Seed.Payloads base z.side z.points xs) :
      Handle base band next z
        (descriptor band next .nil w (firstPtr xs) (lastPtr xs) (.scalar xs.length))
        (physSplitter.scale * p) h
  | closed {w xs c p h} (tree : physSplitter.closed w (Splitter.values xs) c p h)
      (data : Seed.Payloads base z.side z.points xs)
      (safe : Pointers h (h.keys ∪ base.keys)) :
      Handle base band next z
        (descriptor band next (.scalar 1) w .nil .nil (.scalar xs.length)) p h

/-- The innermost heap is the band layout. Each step owns the descriptor
and exactly the tree rows consumed by its destructor. -/
inductive Forest (base : Rows 10) (band : ℕ) :
    Word → List Segment → ℕ → Rows 10 → Prop
  | nil : Forest base band .nil [] 0 base
  | cons {addr next z zs row p q tree rest}
      (handle : Handle base band next z row p tree)
      (tail : Forest base band next zs q rest)
      (sep : tree.Disjoint rest) (fresh : addr ∉ tree ∪ rest) :
      Forest base band (.ptr addr) (z::zs) (p+q) ((tree ∪ rest).insert addr row)

variable {base h : Rows 10} {band p : ℕ} {w : Word} {xs : List Item}
    {zs : List Segment}

theorem roots (a : OpenShape w xs p h) {j : ℕ}
    (m : w = .ptr j ∨ firstPtr xs = .ptr j ∨ lastPtr xs = .ptr j) : j ∈ h.keys := by
  cases a with
  | empty => simp [firstPtr,lastPtr,FingerTree24Mut.optPtr] at m
  | live model =>
    have ne := model.nonempty
    obtain ⟨_,t,rfl,rfl,_,_,keys,_⟩ := model
    rw [keys,List.mem_toFinset]
    rw [firstPtr,lastPtr,List.head?_eq_some_head ne,List.getLast?_eq_getLast_of_ne_nil ne] at m
    change Word.ptr _ = Word.ptr j ∨ Word.ptr _ = Word.ptr j ∨ Word.ptr _ = Word.ptr j at m
    rcases m with e|e|e <;> obtain rfl := Word.ptr.inj e
    · exact FingerTree24SplitJoin.root_mem t
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.head_mem ne))
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getLast_mem ne))

theorem Handle.space {next z row} (a : Handle base band next z row p h) :
    h.keys.card ≤ physSplitter.C * (1+z.points.length) := by
  have bound : 1000 ≤ physSplitter.C := Splitter.Full.cap_min
  cases a with
  | @opened w xs p h tree pay =>
    have len : xs.length = z.points.length := List.Forall₂.length_eq pay
    have sz : h.keys.card ≤ 2*xs.length := by
      cases tree with
      | empty => simp
      | live model => exact model.card_le
    exact sz.trans (Nat.mul_le_mul (by omega) (by omega))
  | @closed w xs c p h tree pay _ =>
    have len : xs.length = z.points.length := List.Forall₂.length_eq pay
    simpa only [Splitter.values,List.length_map,len] using physSplitter.space tree

theorem Handle.safe {next z row} (a : Handle base band next z row p h) :
    Pointers h (h.keys ∪ base.keys) := by
  cases a with
  | opened shape pay => exact fun _ _ lk f j ptr =>
      Finset.mem_union.mpr (Seed.tree_closed shape pay lk f j ptr)
  | closed _ _ safe => exact safe

theorem Handle.links {next z row} (a : Handle base band next z row p h)
    {j : ℕ} {f : Fin 10} (ptr : row f = .ptr j) :
    j = band ∨ next = .ptr j ∨ j ∈ h.keys := by
  cases a with
  | opened shape _ =>
    fin_cases f <;> simp +decide [descriptor] at ptr
    · exact .inl ptr.symm
    · exact .inr (.inl ptr)
    · exact .inr (.inr (roots shape (.inl ptr)))
    · exact .inr (.inr (roots shape (.inr (.inl ptr))))
    exact .inr (.inr (roots shape (.inr (.inr ptr))))
  | closed tree _ _ =>
    fin_cases f <;> simp +decide [descriptor] at ptr
    · exact .inl ptr.symm
    · exact .inr (.inl ptr)
    right; right
    rcases tree with ⟨e,_⟩ | ⟨_,_,_,⟨i,r,e,_,_,_,rfl⟩,_⟩
    · simp [e] at ptr
    obtain rfl := Word.ptr.inj (e.symm.trans ptr)
    exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl))

theorem Forest.contains (a : Forest base band w zs p h) : Seed.Contains base h := by
  induction a with
  | nil => exact fun _ _ l => l
  | @cons addr _ _ _ _ _ _ _ _ _ _ sep fresh ih =>
    intro i r l
    have lk := under sep (ih _ _ l)
    exact (Finmap.lookup_insert_of_ne _ (fun (e : i = addr) => fresh (e ▸ Finmap.mem_iff.mpr ⟨_,lk⟩))).trans lk

theorem Forest.space (a : Forest base band w zs p h) :
    h.keys.card ≤ base.keys.card + (physSplitter.C+1)*mass zs := by
  induction a with
  | nil => simp [mass]
  | @cons i next z zs r p q tree rest one _ sep fresh ih =>
    have le := one.space
    rw [keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),rows_union_card sep,
      show mass (z::zs) = 1+z.points.length + mass zs from rfl,Nat.mul_add,Nat.add_mul]
    omega

theorem Forest.front (a : Forest base band w zs p h) {i} (e : w = .ptr i) : i ∈ h.keys := by
  cases a with
  | nil => contradiction
  | cons =>
    obtain rfl := Word.ptr.inj e
    exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl))

end DCH.Unified.Merger.MergerReplace
