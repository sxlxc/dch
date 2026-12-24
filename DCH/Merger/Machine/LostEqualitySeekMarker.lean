module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualityRowTags

/-! Test an emitted crossing against the old marked interval. Only
field one of each site, its tag and two homogeneous column fields
are read. The walk cannot go past its supplied stop. A fault or
exhausted visit allowance is distinct from absence. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean
open scoped Classical


def markerStep (h : Storage) (num den : ℝ) (cur : Word) : Option (Word × Option ℕ) := do
  let .ptr i := cur | none
  let next ← read h i 1
  let tag ← read h i 4
  match tag with
  | .nil => return (next,none)
  | .ptr j =>
    let .scalar a ← read h j 0 | none
    let .scalar b ← read h j 7 | none
    return (next,if num*b=a*den then some j else none)
  | _ => none

/-- The stop test costs one. A visit allows four field reads,
two products, a comparison and seven tag and control operations. -/
def seekMarker (h : Storage) (num den : ℝ) (stop : Word) :
    ℕ → Word → TimeM ℕ (Option (Option ℕ))
  | 0,cur => do
    TimeM.tick 1
    pure (if cur=stop then some none else none)
  | n+1,cur => do
    TimeM.tick 1
    if cur=stop then return some none
    TimeM.tick 14
    match markerStep h num den cur with
    | none => pure none
    | some (_,some j) => pure (some (some j))
    | some (next,none) => seekMarker h num den stop n next

def firstAt (x : ℝ) : List (ℕ × ℝ) → Option ℕ
  | [] => none
  | (j,y)::rest => if x=y then some j else firstAt x rest

theorem firstAt_present (x : ℝ) (xs : List (ℕ × ℝ)) (i : ℕ)
    (same : ∀j,(j,x)∈xs → j=i) :
    firstAt x xs=if (i,x)∈xs then some i else none := by
  induction xs with
  | nil => simp [firstAt]
  | cons a xs ih =>
    obtain ⟨j,y⟩ := a
    by_cases eq : x=y
    · subst y
      obtain rfl := same j List.mem_cons_self
      simp [firstAt]
    · simp [firstAt,eq,ih (fun k m => same k (.tail _ m))]

variable {h : Storage} {P : Set ℕ} {pub : Point→EndRow} {xs : List SiteRow}
  {ks : List SiteKey} {stop : Word}

theorem marker_step {k v} (row : SiteRow.Stored v h stop) (mk : Mark h P pub k v)
    (x den : ℝ) (pos : 0<den) :
    markerStep h (x*den) den (.ptr v.addr)=some (stop,
      ((eventValue pub k).filter (fun r => decide (x=r.2))).map Prod.fst) := by
  have tag := mk.publicId
  cases e : crossingOf k with
  | none =>
    simp [markerStep,row.1,tag,crossingWord,name,eventValue,e]
  | some q =>
    obtain ⟨b,bp,num,div⟩ := (mk.crossing q (by simp [e])).2
    have eq : x*den*b=(pub q).column*b*den ↔ x=(pub q).column := by
      rw [mul_right_comm x, mul_left_inj' pos.ne',mul_left_inj' bp.ne']
    change read h (pub q).addr 0=some (.scalar ((pub q).column*b)) at num
    change read h (pub q).addr 7=some (.scalar b) at div
    by_cases match_ : x=(pub q).column <;>
      simp [markerStep,row.1,tag,crossingWord,name,eventValue,e,num,div,eq,match_,Option.filter]
    rw [mul_right_comm (pub q).column]

theorem seek_marker (seg : Segment h stop xs) (marks : Marks h P pub ks xs)
    (x den : ℝ) (pos : 0<den) {fuel} (enough : xs.length≤fuel) :
    let call := seekMarker h (x*den) den stop fuel (headTo stop xs)
    call.ret=some (firstAt x (ks.filterMap (eventValue pub))) ∧ call.time≤15*xs.length+1 := by
  induction marks generalizing fuel with
  | nil =>
    cases fuel <;> simp [seekMarker,headTo,firstAt,TimeM.time_tick]
  | @cons k v ks xs mark _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have tail_ := ih seg.2.2 (Nat.le_of_succ_le_succ enough)
      have step := marker_step seg.1 mark x den pos
      have ne := seg.2.1
      have atHead : headTo stop (v::xs)=.ptr v.addr := rfl
      cases val : eventValue pub k with
      | none =>
        simp only [val,Option.filter_none,Option.map_none] at step
        simp only [atHead,seekMarker,ne,ite_false,step,TimeM.ret_bind,
          TimeM.time_bind,TimeM.time_tick,List.filterMap_cons,val,List.length_cons]
        refine ⟨tail_.1,?_⟩
        have bound := tail_.2
        omega
      | some r =>
        obtain ⟨j,y⟩ := r
        by_cases eq : x=y
        · simp [val,eq,Option.filter] at step
          simp [atHead,seekMarker,ne,step,TimeM.ret_bind,TimeM.time_bind,
            TimeM.time_tick,val,firstAt,eq]
          omega
        · simp [val,eq,Option.filter] at step
          simp only [atHead,seekMarker,ne,ite_false,step,TimeM.ret_bind,
            TimeM.time_bind,TimeM.time_tick,List.filterMap_cons,val,List.length_cons,firstAt,eq]
          refine ⟨tail_.1,?_⟩
          have bound := tail_.2
          omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
