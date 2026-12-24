module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.ReverseJoinedRead

/-! Update the two anchor rays and the intervening candidates. Only a moving boundary row, the right anchor and the packet are inputs to the traversal. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.CandidateWindow
open Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S V T : Finset Point} {v : SpliceView} {l r : Point}

structure Row where
  point : Point
  left : Option ℝ
  right : Option ℝ

def view (u : SiteInput S) : Row := ⟨u.p,u.ray.toLeft,u.ray.toRight⟩

def raw (before : Option Point) (p : Point) (after_ : Option Point) : Row :=
  ⟨p,before.map (fun q => edgeSlope q p),after_.map (fun q => edgeSlope p q)⟩

def rows (before after_ : Option Point) : List Point → List Row
  | [] => []
  | p::ps => raw before p (ps.head?.or after_) :: rows (some p) after_ ps

theorem rows_points (a b : Option Point) (xs : List Point) :
    (rows a b xs).map Row.point=xs := by
  induction xs generalizing a <;> simp_all [rows,raw]

theorem full (a : Option Point) (xs : List Point) :
    rows a none xs=(records a xs).map fun n => raw n.prev n.point n.next := by
  induction xs generalizing a with
  | nil => rfl
  | cons z zs ih =>
    simp only [rows,records,List.map_cons,ih]
    cases zs.head? <;> rfl

theorem canonical (tab : CandidateTable S) :
    tab.data.toList.map view=rows none none (UpperChain S) := by
  have unique : Function.Injective (SiteInput.p : SiteInput S → Point) := fun _ _ eq => SiteInput.unique eq
  have same := (List.map_injective_iff.mpr unique) (tab.points.trans (CandidateTable.build S).points.symm)
  rw [same,full]
  simp only [CandidateTable.build,List.map_pmap,view,Neighbors.siteInput,raw,List.pmap_eq_map]

theorem rows_append (a b : Option Point) (xs ys : List Point) :
    rows a b (xs++ys)=rows a (ys.head?.or b) xs++rows (xs.getLast?.or a) b ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons z zs ih =>
    rw [List.cons_append,rows,rows,List.cons_append,ih]
    cases zs with
    | nil => rfl
    | cons w ws =>
      rw [List.getLast?_cons_of_ne_nil (by simp : w::ws≠[])]
      cases eq : (w::ws).getLast? with
      | none =>
        simp at eq
      | some => rfl

theorem window (pre middle tail : List Point) (l r : Point) :
    rows none none (pre++(l::middle++[r])++tail)=
      rows none (some l) pre++rows pre.getLast? tail.head? (l::middle++[r])++rows (some r) none tail := by
  rw [rows_append,rows_append]
  have last : (l::(middle++[r])).getLast?=some r := by
    exact List.getLast?_append_of_ne_nil (l::middle) (by simp : [r]≠[])
  simp only [List.getLast?_append,List.cons_append,List.head?_cons,last]
  cases pre.getLast? <;> cases tail.head? <;> rfl

/-- One slope computation and a row allocation per link. At the last
link also write the remaining anchor and the terminal pointer. -/
def fill (a b : Row) : List Point → TimeM ℕ (List Row)
  | [] => do
    TimeM.tick 30
    let m := edgeSlope a.point b.point
    pure [{a with right:=some m},{b with left:=some m}]
  | q::qs => do
    TimeM.tick 22
    let m := edgeSlope a.point q
    let next ← fill ⟨q,some m,none⟩ b qs
    pure ({a with right:=some m}::next)

theorem fill_run (a b u w : Option Point) (l r : Point) (xs : List Point) :
    let result := fill (raw a l u) (raw w r b) xs
    result.ret=rows a b (l::xs++[r]) ∧ result.time=22*xs.length+30 := by
  induction xs generalizing a l u with
  | nil => simp [fill,rows,raw,Option.or]
  | cons z zs ih =>
    obtain ⟨same,time⟩ := ih (some l) none z
    simp only [fill,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,TimeM.time_pure]
    change {raw a l u with right:=some (edgeSlope l z)}::
        (fill (raw (some l) z none) (raw w r b) zs).ret=_ ∧
      22+((fill (raw (some l) z none) (raw w r b) zs).time+0)=_
    rw [same,time,List.length_cons]
    exact ⟨rfl,by omega⟩

end DCH.Merger.CandidateWindow
