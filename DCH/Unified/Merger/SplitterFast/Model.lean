module
public import DCH.Unified.Merger.SplitterFast.Arity
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


variable {xs : List Item} {a : Rows}

theorem assemble {h u p : ℕ} {ys : List Item} {cs : List (Word × List Item)}
    (len : cs.length = ys.length+1) (lo : 1 ≤ ys.length) (hi : ys.length ≤ 3)
    (g : RowSpec xs a h u p ys cs) :
    Piece xs a (h+1) (.ptr p) (.ptr u,interleave (cs.map Prod.snd) ys) := by
  have : ys.length = 1 ∨ ys.length = 2 ∨ ys.length = 3 := by omega
  rcases this with e|e|e
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp e
    obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp len
    exact assemble1 g
  · obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp e
    obtain ⟨b,c,d,rfl⟩ := List.length_eq_three.mp len
    exact assemble2 g
  · obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp e
    obtain ⟨b,c,d,e,rfl⟩ := List.length_eq_four.mp len
    exact assemble3 g

def emptyKids (ys : List Item) : List (Word × List Item) :=
  List.replicate (ys.length+1) (.nil,[])

theorem emptyOrder (ys : List Item) :
    interleave ((emptyKids ys).map Prod.snd) ys = ys := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    change [] ++ [x] ++ interleave ((emptyKids ys).map Prod.snd) ys = _
    rw [ih];rfl

theorem emptyAt (ys : List Item) (i : ℕ) : childAt (emptyKids ys) i = .nil := by
  simp [childAt,emptyKids,List.getElem?_replicate]
  split <;> rfl

def pieceOf {h : ℕ} (t : NTree h) : Word × List Item := (.ptr t.rootAddr,t.inOrder)

theorem childAddr {h : ℕ} (cs : List (NTree h)) (i : ℕ) :
    childAt (cs.map pieceOf) i = optPtr (cs[i]?.map NTree.rootAddr) := by
  rw [childAt,List.getElem?_map]
  cases cs[i]? <;> rfl

theorem buildPiece {h p : ℕ} {t : NTree h} (st : t.NodesStored a p) :
    Piece xs a (h+1) (.ptr p) (pieceOf t) := by
  induction h generalizing p with
  | zero =>
    rw [NTree.NodesStored] at st
    obtain ⟨⟨r,lk,up,c0,c1,c2,c3,x,y,z⟩,stored⟩ := st
    change Piece xs a 1 (.ptr p) (.ptr t.addr,t.items)
    have g : RowSpec xs a 0 t.addr p t.items (emptyKids t.items) := by
      refine ⟨r,lk,up,?_,?_,?_,?_,x,y,z,stored,?_⟩
      · rw [emptyAt,c0]
      · rw [emptyAt,c1]
      · rw [emptyAt,c2]
      · rw [emptyAt,c3]
      intro c m pre suf _
      have : c = (.nil,[]) := (List.mem_replicate.mp m).2
      simp [this,Segment]
    simpa only [emptyOrder] using assemble (by simp [emptyKids]) t.hlo t.hhi g
  | succ h ih =>
    rw [NTree.NodesStored] at st
    obtain ⟨⟨r,lk,up,c0,c1,c2,c3,x,y,z⟩,stored,children⟩ := st
    have g : RowSpec xs a (h+1) t.addr p t.items (t.children.map pieceOf) := by
      refine ⟨r,lk,up,?_,?_,?_,?_,x,y,z,stored,?_⟩
      · rw [childAddr,c0]
      · rw [childAddr,c1]
      · rw [childAddr,c2]
      · rw [childAddr,c3]
      intro c m
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
      exact ih (children b hb)
    simpa only [List.map_map,Function.comp_def,pieceOf,NTree.rootAddr,NTree.inOrder] using
      assemble (by rw [List.length_map,t.hlen]) t.hlo t.hhi g

theorem rootSegment {p k : ℕ} (m : Tree24Model p xs k a) :
    ∃ h, Segment xs a (h+1) 0 (xs.length+1) (.ptr p) (.ptr p) := by
  obtain ⟨h,t,rfl,rfl,_,_,_,st,_⟩ := m
  exact ⟨h,by simpa [pieceOf] using buildPiece (xs:=t.inOrder) st [] [] (by simp [pieceOf])⟩
