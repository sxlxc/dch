module
public import DCH.Unified.Merger.DisjointCoreCreate.Own
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split rightRead leftRead)
open SymbolicCreate (HeapSub)
open DCH.JoinDelete.Physical (Directory)
open MergerReplace.Search (model atAddr)
open TaggedBridgeSearch

variable {d : Directory} {I : Inputs} {b : Bool} {h g k f : Heap} {xs ys out : List Loc}
  {l n : Word}

structure Pieces (h f : Heap) (xs : List Loc) : Prop where
  parts : ∃ a g, Split h g (a ∪ f) ∧ a.Disjoint f ∧ Inventory a (inv xs) ∧
    Inventory g (xs.map Loc.node) ∧ locators.owns (first xs) a ∧
    search.owns (front (xs.map Loc.node)) g

theorem pieces (a : SourceView d I b f h l n xs k) (sub : HeapSub k h)
    (ready : ∀ v ∈ out, Ready h v) (nd : (ids out).Nodup) :
    Pieces (doubly k out) (doubly f out) xs := by
  obtain ⟨z,g,part,sep,zi,gi,_⟩ := a.storage
  have one := after_split out part
  have two := after_split out (show Split (z ∪ f) z f from ⟨rfl,sep⟩)
  rw [two.eq] at one
  have loc := zi.same (after_keys out z)
  have tree := gi.same (after_keys out g)
  have inc := after_sub out sub
  have zsub : HeapSub (doubly z out) (doubly h out) := by
    intro i r lk
    apply inc
    rw [one.eq]
    exact rightRead one.sep (leftRead lk)
  have gsub : HeapSub (doubly g out) (doubly h out) := fun _ _ lk => inc _ _ (one.read lk)
  refine ⟨_,_,one,two.sep,loc,tree,walk_owns (walk a.rows ready nd) zsub loc.keys loc.simple,
    atAddr (xs.map Loc.node),(fun i => .ptr (atAddr (ids xs) i)),⟨model (xs.map Loc.point),fun _ _ => none⟩,
    ⟨a.search.toLayout,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨r,lk,_,_,code⟩ := a.search.pointRow hi
    apply tree.read gsub _ ((doubly_away (scalar_away lk code ready)).trans (a.search.nodeRow i hi))
    have lt : i < (xs.map Loc.node).length := by
      change i < (xs.map Loc.point).length at hi
      simpa using hi
    rw [atAddr,List.getElem?_eq_getElem lt];exact List.getElem_mem lt
  · rw [tree.keys,SymChain.length,model,show (xs.map Loc.point).length =
      (xs.map Loc.node).length by simp,chainKeys_list]
  rw [SymChain.length,model,show (xs.map Loc.point).length =
    (xs.map Loc.node).length by simp]
  cases xs <;> rfl

structure Partition (h f : Heap) (xs ys : List Loc) : Prop where
  parts : ∃ g k a b, Split h (g ∪ (k ∪ (a ∪ b))) f ∧
    g.Disjoint (k ∪ (a ∪ b)) ∧ k.Disjoint (a ∪ b) ∧ a.Disjoint b ∧
    Inventory g (xs.map Loc.node) ∧ Inventory k (ys.map Loc.node) ∧
    Inventory a (inv xs) ∧ Inventory b (inv ys) ∧
    search.owns (front (xs.map Loc.node)) g ∧ search.owns (front (ys.map Loc.node)) k ∧
    locators.owns (first xs) a ∧ locators.owns (first ys) b

theorem combine (l : Pieces k f xs) (r : Pieces h k ys) : Partition h f xs ys := by
  obtain ⟨a,g,p,af,ia,ig,la,lg⟩ := l.parts
  obtain ⟨b,m,q,bk,ib,im,lb,lm⟩ := r.parts
  rw [p.eq] at q bk
  have ba := rows_disjoint_union_right.mp bk
  have mb := rows_disjoint_union_right.mp q.sep
  have mg := rows_disjoint_union_right.mp mb.2
  have ga := rows_disjoint_union_right.mp p.sep
  have bf := rows_disjoint_union_right.mp ba.2
  have mf := rows_disjoint_union_right.mp mg.2
  have ab := rows_disjoint_comm bf.1
  have gb := rows_disjoint_comm ba.1
  have gm := rows_disjoint_comm mg.1
  have sep : g.Disjoint (m ∪ (a ∪ b)) :=
    rows_disjoint_union_right.mpr ⟨gm,rows_disjoint_union_right.mpr ⟨ga.1,gb⟩⟩
  refine ⟨g,m,a,b,⟨?_,rows_disjoint_union_left.mpr ⟨ga.2,rows_disjoint_union_left.mpr
    ⟨mf.2,rows_disjoint_union_left.mpr ⟨af,bf.2⟩⟩⟩⟩,sep,
    rows_disjoint_union_right.mpr ⟨mf.1,mb.1⟩,ab,ig,im,ia,ib,lg,lm,la,lb⟩
  rw [q.eq,← Finmap.union_assoc (s₁:=b),rows_union_comm ba.1,Finmap.union_assoc (s₁:=g),
    ← Finmap.union_assoc (s₁:=m),rows_union_comm mg.1,← Finmap.union_assoc (s₁:=b),
    rows_union_comm bf.1]
  simp only [Finmap.union_assoc]

end DCH.Unified.Merger.DisjointCoreCreate
