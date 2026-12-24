module

public import DCH.Parametric.SymbolicJournal
import Mathlib.Tactic

/-! Equivariance of the observable chunk records. Only the primary
envelope order, the chunk sizes and the order of the input records enter
the proof. Merger internal states and tree balancing can differ. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree Tournament ChainTree
open scoped Classical

namespace Lifted

variable {α β : Type*}

def chunkMap (f : α→β) (c : Chunks α) : Chunks β :=
  ⟨c.doneRev.map (List.map f),c.pendingRev.map f,c.count⟩

theorem chunk_push (f : α→β) (s : Chunks α) (h : ℕ) (x : α) :
    (chunkMap f s).push h (f x)=chunkMap f (s.push h x) := by
  simp only [Chunks.push,chunkMap]
  by_cases q : s.count+1=2*h <;> simp only [q,ite_true,ite_false,List.map_cons,List.map_reverse,List.map_drop,List.map_take]

theorem chunk_finish (f : α→β) (s : Chunks α) :
    (chunkMap f s).finish=s.finish.map (List.map f) := by
  unfold Chunks.finish;by_cases eq : s.count=0 <;> simp [chunkMap,eq,List.map_reverse]

theorem pack_map (f : α→β) (h : ℕ) (xs : List α) :
    packList h (xs.map f)=(packList h xs).map (List.map f) := by
  have general (s : Chunks α) : (xs.map f).foldl (Chunks.push h) (chunkMap f s) =
      chunkMap f (xs.foldl (Chunks.push h) s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons p ps ih => simp [chunk_push,ih]
  exact (congrArg Chunks.finish (general Chunks.empty)).trans (chunk_finish ..)

def piece (f : Point→Point) (c : Piece) : Piece :=
  ⟨c.name,f c.first,c.rest.map f,f c.last,by
    have eq := congrArg (Option.map f) c.endpoint
    simpa only [←List.getLast?_map,List.map_cons,Option.map_some] using eq⟩

@[simp] theorem piece_points (f : Point→Point) (c : Piece) : (piece f c).points=c.points.map f := rfl

theorem pieces_map (f : Point→Point) (base : ℕ) (xs : List (List Point)) :
    pieces base (xs.map (List.map f))=(pieces base xs).map (piece f) := by
  induction xs generalizing base with
  | nil => rfl
  | cons c xs ih =>
    cases c with
    | nil => exact ih base
    | cons p ps =>
      simp only [List.map_cons,pieces,ih]
      congr 1
      unfold piece;congr 1
      exact List.getLast_map (f:=f) (l:=p::ps) _

/-- The observable part of a chunk tree is its ordered list of
(nonempty) named point sequences. -/
def Trees (f : Point→Point) (a b : Catalog.Tree) := sequence b=(sequence a).map (piece f)

theorem build_sequence (base h : ℕ) (xs : List Point) :
    sequence (build base h xs).ret.tree=(build base h xs).ret.born := by
  let pcs := pieces base (packList h xs)
  exact (finishRoots (h:=0) pcs).property.1.trans (by change contents (h:=0) pcs=pcs;simp [contents,level])

theorem build_map (f : Point→Point) (base h : ℕ) (xs : List Point) :
    let a := (build base h xs).ret
    let b := (build base h (xs.map f)).ret
    Trees f a.tree b.tree ∧ b.born=a.born.map (piece f) ∧ b.next=a.next := by
  have made : (build base h (xs.map f)).ret.born=((build base h xs).ret.born).map (piece f) := by
    change pieces base (packList h (xs.map f))=_
    rw [pack_map,pieces_map];rfl
  exact ⟨(build_sequence ..).trans (made.trans (congrArg (List.map (piece f)) (build_sequence ..).symm)),
    made,by change base+(build base h (xs.map f)).ret.born.length=base+(build base h xs).ret.born.length;rw [made,List.length_map]⟩

theorem erase_image (f : Point≃Point) (S : Finset Point) (p : Point) :
    (S.erase p).image f=(S.image f).erase (f p) := by ext a; obtain ⟨x,rfl⟩ := f.surjective a;simp [f.injective.mem_finset_image]

def Coherent (f : Point≃Point) (S : Finset Point) := ∀ B⊆S, UpperChain (B.image f)=(UpperChain B).map f

def pointEquiv (e : Columns.Dictionary.Key ≃o Columns.Dictionary.Key) : Point≃Point where
  toFun := Sentinels.Symbolic.inversePoint e
  invFun := Relabel.point e.toOrderEmbedding
  left_inv := Sentinels.Symbolic.relabel_inverse e
  right_inv x := congrArg ofLex (e.symm_apply_apply (toLex x))

theorem coherent_of {tag : Point→ℕ} {η : ℝ} (S : Finset Point) (f : Point≃Point)
    (agrees : ∀ p∈S,f p=Perturb.lift (Perturb.serialError tag) η p)
    (good : ∀ B⊆S, UpperChain (B.image (Perturb.lift (Perturb.serialError tag) η))=
      (UpperChain B).map (Perturb.lift (Perturb.serialError tag) η)) : Coherent f S := by
  intro B sub
  rw [Finset.image_congr (g:=Perturb.lift (Perturb.serialError tag) η) (s:=B) (fun p mp => agrees p (sub mp)),good B sub]
  exact List.map_congr_left fun p m => (agrees _ (sub (upperVertices_subset _ (mem_upperChain.mp m)))).symm

end Lifted
end DCH.Parametric.Outer.Catalog
