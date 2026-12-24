module
public import DCH.Unified.Merger.SplitterFast.Node
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


def childAt (cs : List (Word × List Item)) (i : ℕ) := (cs[i]?.map Prod.fst).getD .nil
def RowSpec (xs : List Item) (a : Rows) (h u p : ℕ) (ys : List Item) (cs : List (Word × List Item)) :=
  ∃ r, a.lookup u = some r ∧ r parentField = .ptr p ∧
    r child0Field = childAt cs 0 ∧ r child1Field = childAt cs 1 ∧
    r child2Field = childAt cs 2 ∧ r child3Field = childAt cs 3 ∧
    r item0Field = optPtr (ys[0]?.map Item.addr) ∧
    r item1Field = optPtr (ys[1]?.map Item.addr) ∧
    r item2Field = optPtr (ys[2]?.map Item.addr) ∧
    (∀ x ∈ ys, ItemStored a u x) ∧ (∀ c ∈ cs, Piece xs a h (.ptr u) c)

theorem assemble1 {xs : List Item} {a : Rows} {h u p : ℕ} {x : Item}
    {b c : Word × List Item} (g : RowSpec xs a h u p [x] [b,c]) :
    Piece xs a (h+1) (.ptr p) (.ptr u,interleave ([b,c].map Prod.snd) [x]) := by
  intro pre suf eq
  obtain ⟨r,lk,par,a0,a1,a2,a3,v0,v1,v2,stored,sub⟩ := g
  simp only [List.map_cons,List.map_nil,interleave] at eq ⊢
  simp [childAt,optPtr] at a0 a1 a2 a3 v0 v1 v2
  let i0 := (pre ++ b.2).length+1
  have t0 := atPivot (pre:=pre ++ b.2) (suf:=c.2 ++ suf)
    (by simpa [List.append_assoc] using eq : xs = _ ++ x :: _) (stored x (by simp))
  change ptr xs i0 = _ ∧ Link a (ptr xs i0) _ _ at t0
  have g0 := sub b (by simp) (pre) ([x] ++ c.2 ++ suf)
    (by simpa [List.append_assoc] using eq)
  have g1 := sub c (by simp) (pre ++ b.2 ++ [x]) (suf)
    (by simpa [List.append_assoc] using eq)
  have back : lastChild r = c.1 := by
    simp [lastChild,alt,a3,a2,a1]
  rw [Segment]
  refine ⟨⟨u,r,i0,i0,i0⟩,rfl,par,⟨lk,?_,?_,?_,t0.2,t0.2,?_,?_⟩,?_,?_,?_,?_⟩
  · exact v0.trans t0.1.symm
  · change middle r = ptr xs i0
    simp [middle,alt,v1,v0,t0.1]
  · change rightmost r = ptr xs i0
    simp [rightmost,alt,v2,middle,v1,v0,t0.1]
  all_goals simp only [back,a0,i0,List.length_append,List.length_cons,List.length_nil,Nat.add_assoc] at *
  all_goals intros;omega

theorem assemble2 {xs : List Item} {a : Rows} {h u p : ℕ} {x y : Item}
    {b c d : Word × List Item} (g : RowSpec xs a h u p [x,y] [b,c,d]) :
    Piece xs a (h+1) (.ptr p) (.ptr u,interleave ([b,c,d].map Prod.snd) [x,y]) := by
  intro pre suf eq
  obtain ⟨r,lk,par,a0,a1,a2,a3,v0,v1,v2,stored,sub⟩ := g
  simp only [List.map_cons,List.map_nil,interleave] at eq ⊢
  simp [childAt,optPtr] at a0 a1 a2 a3 v0 v1 v2
  let i0 := (pre ++ b.2).length+1
  have t0 := atPivot (pre:=pre ++ b.2) (suf:=c.2 ++ [y] ++ d.2 ++ suf)
    (by simpa [List.append_assoc] using eq : xs = _ ++ x :: _) (stored x (by simp))
  change ptr xs i0 = _ ∧ Link a (ptr xs i0) _ _ at t0
  let i1 := (pre ++ b.2 ++ [x] ++ c.2).length+1
  have t1 := atPivot (pre:=pre ++ b.2 ++ [x] ++ c.2) (suf:=d.2 ++ suf)
    (by simpa [List.append_assoc] using eq : xs = _ ++ y :: _) (stored y (by simp))
  change ptr xs i1 = _ ∧ Link a (ptr xs i1) _ _ at t1
  have g0 := sub b (by simp) (pre) ([x] ++ c.2 ++ [y] ++ d.2 ++ suf)
    (by simpa [List.append_assoc] using eq)
  have g1 := sub c (by simp) (pre ++ b.2 ++ [x]) ([y] ++ d.2 ++ suf)
    (by simpa [List.append_assoc] using eq)
  have g2 := sub d (by simp) (pre ++ b.2 ++ [x] ++ c.2 ++ [y]) (suf)
    (by simpa [List.append_assoc] using eq)
  have back : lastChild r = d.1 := by
    simp [lastChild,alt,a3,a2,a1,g2.nil_iff]
    intro z;rw [g1.nil_iff.mpr z,g2.nil_iff.mpr z]
  rw [Segment]
  refine ⟨⟨u,r,i0,i1,i1⟩,rfl,par,⟨lk,?_,?_,?_,t0.2,t1.2,?_,?_⟩,?_,?_,?_,?_⟩
  · exact v0.trans t0.1.symm
  · change middle r = ptr xs i1
    simp [middle,alt,v1,t1.1]
  · change rightmost r = ptr xs i1
    simp [rightmost,alt,v2,middle,v1,t1.1]
  all_goals simp only [back,a0,a1,i0,i1,List.length_append,List.length_cons,List.length_nil,Nat.add_assoc] at *
  all_goals intros;omega

theorem assemble3 {xs : List Item} {a : Rows} {h u p : ℕ} {x y z : Item}
    {b c d e : Word × List Item} (g : RowSpec xs a h u p [x,y,z] [b,c,d,e]) :
    Piece xs a (h+1) (.ptr p) (.ptr u,interleave ([b,c,d,e].map Prod.snd) [x,y,z]) := by
  intro pre suf eq
  obtain ⟨r,lk,par,a0,a1,a2,a3,v0,v1,v2,stored,sub⟩ := g
  simp only [List.map_cons,List.map_nil,interleave] at eq ⊢
  simp [childAt,optPtr] at a0 a1 a2 a3 v0 v1 v2
  let i0 := (pre ++ b.2).length+1
  have t0 := atPivot (pre:=pre ++ b.2) (suf:=c.2 ++ [y] ++ d.2 ++ [z] ++ e.2 ++ suf)
    (by simpa [List.append_assoc] using eq : xs = _ ++ x :: _) (stored x (by simp))
  change ptr xs i0 = _ ∧ Link a (ptr xs i0) _ _ at t0
  let i1 := (pre ++ b.2 ++ [x] ++ c.2).length+1
  have t1 := atPivot (pre:=pre ++ b.2 ++ [x] ++ c.2) (suf:=d.2 ++ [z] ++ e.2 ++ suf)
    (by simpa [List.append_assoc] using eq : xs = _ ++ y :: _) (stored y (by simp))
  change ptr xs i1 = _ ∧ Link a (ptr xs i1) _ _ at t1
  let i2 := (pre ++ b.2 ++ [x] ++ c.2 ++ [y] ++ d.2).length+1
  have t2 := atPivot (pre:=pre ++ b.2 ++ [x] ++ c.2 ++ [y] ++ d.2) (suf:=e.2 ++ suf)
    (by simpa [List.append_assoc] using eq : xs = _ ++ z :: _) (stored z (by simp))
  change ptr xs i2 = _ ∧ Link a (ptr xs i2) _ _ at t2
  have g0 := sub b (by simp) (pre) ([x] ++ c.2 ++ [y] ++ d.2 ++ [z] ++ e.2 ++ suf)
    (by simpa [List.append_assoc] using eq)
  have g1 := sub c (by simp) (pre ++ b.2 ++ [x]) ([y] ++ d.2 ++ [z] ++ e.2 ++ suf)
    (by simpa [List.append_assoc] using eq)
  have g2 := sub d (by simp) (pre ++ b.2 ++ [x] ++ c.2 ++ [y]) ([z] ++ e.2 ++ suf)
    (by simpa [List.append_assoc] using eq)
  have g3 := sub e (by simp) (pre ++ b.2 ++ [x] ++ c.2 ++ [y] ++ d.2 ++ [z]) (suf)
    (by simpa [List.append_assoc] using eq)
  have back : lastChild r = e.1 := by
    simp only [lastChild,alt,a3,a2,a1,g3.nil_iff,g2.nil_iff]
    split
    · rename_i z;rw [g1.nil_iff.mpr z,g3.nil_iff.mpr z]
    · rfl
  rw [Segment]
  refine ⟨⟨u,r,i0,i1,i2⟩,rfl,par,⟨lk,?_,?_,?_,t0.2,t2.2,?_,?_⟩,?_,?_,?_,?_⟩
  · exact v0.trans t0.1.symm
  · change middle r = ptr xs i1
    simp [middle,alt,v1,t1.1]
  · change rightmost r = ptr xs i2
    simp [rightmost,alt,v2,t2.1]
  all_goals simp only [back,a0,a1,a2,i0,i1,i2,List.length_append,List.length_cons,List.length_nil,Nat.add_assoc] at *
  all_goals intros;omega
