module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CandidateWindow
public import DCH.Merger.PacketColumns

/-! The two outer rows of the detached triple carry the slopes toward the unchanged wings. The emitted list also supplies the local column array used by Phase II. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.CandidateWindow
open Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S V T : Finset Point} {v : SpliceView} {l r : Point}

/-- The prefix and suffix describe untouched links of the original table.
The three rows between them are read from the pivot and its two neighbors. -/
def Edit (old : CandidateTable V) (v : SpliceView) (l r : Point) (next : CandidateTable T)
    (ticks : ℕ) : Prop :=
  ∃pre a pivot b tail,
    old.data.toList.map view=pre++[a,pivot,b]++tail ∧
    a.point=l ∧ pivot.point=v.old ∧ b.point=r ∧
    let out := fill a b v.fresh
    next.data.toList.map view=pre++out.ret++tail ∧ out.ret.map Row.point=v.patch ∧
    out.ret.length=v.fresh.length+2 ∧ ticks=out.time+26

def Columns (edit : v.Valid V T) (l r : Point) (back : ColumnArray (UpperChain T)) :=
  let local_ := edit.packetColumns
  let ghost := edit.packetArray back
  local_.keys.size=v.patch.length ∧ ghost.keys.size=v.patch.length ∧
    (∀ i (a : i<local_.keys.size) (b : i<ghost.keys.size),local_.keys.get ⟨i,a⟩=ghost.keys.get ⟨i,b⟩) ∧
    (∀ x∈Set.Icc l.1 r.1,local_.vertical x=ghost.vertical x)

theorem run (old : CandidateTable V) (edit : v.Valid V T)
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) :
    ∃next : CandidateTable T,∃back : ColumnArray (UpperChain T),
      Edit old v l r next (22*v.fresh.length+56) ∧ Columns edit l r back ∧ ∀x,back.Valid x := by
  let initial := v.prefixPart.getLast?
  let final_ := v.suffixPart.head?
  let prev := rows none (some l) v.prefixPart
  let tail := rows (some r) none v.suffixPart
  let one := raw initial l (some v.old)
  let two := raw (some l) v.old (some r)
  let three := raw (some v.old) r final_
  let back := ColumnArray.build (UpperChain T) (upperChain_increasing T)
  let next := CandidateTable.build T
  have before : UpperChain V=v.prefixPart++(l::[v.old]++[r])++v.suffixPart := by
    rw [←edit.before.canonical]
    simp [SpliceView.oldList,left,right,List.append_assoc]
  have cut : v.patch=l::v.fresh++[r] := by simp [SpliceView.patch,left,right]
  have read : old.data.toList.map view=prev++[one,two,three]++tail := by
    rw [canonical,before,window]
    rfl
  have update : next.data.toList.map view=prev++(fill one three v.fresh).ret++tail := by
    rw [canonical,edit.new_patch,cut,window]
    rw [(fill_run initial final_ (some v.old) (some v.old) l r v.fresh).1]
  have made : (fill one three v.fresh).ret.map Row.point=v.patch := by
    rw [(fill_run initial final_ (some v.old) (some v.old) l r v.fresh).1,rows_points,cut]
  have count := congrArg List.length made
  simp only [List.length_map,cut,List.length_cons,List.length_append,List.length_nil] at count
  have work : (fill one three v.fresh).time=22*v.fresh.length+30 :=
    (fill_run initial final_ (some v.old) (some v.old) l r v.fresh).2
  exact ⟨next,back,⟨prev,one,two,three,tail,read,rfl,rfl,rfl,update,made,by omega,by omega⟩,
    edit.packet_columns_simulate back left right,ColumnArray.valid_build _⟩

end DCH.Merger.CandidateWindow
