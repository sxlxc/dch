module

public import DCH.Parametric.PublicationWitness
public import DCH.Parametric.CarryStages

/-! Follow the actual list of intermediate g-way primary merges,
placing witness spans after each publication. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance IntervalTree.Ledger Finset
open scoped Classical

theorem CarryStages.witness {σ rep V E h j} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable V) (arity : 2≤degree j) (pos : 0<h) (pool : Finset ℕ) (inj : Set.InjOn point pool)
    {vs out : List (View h)} {bs : List (Birth (σ:=σ) rep)} {js : List Promotion} (st : CarryStages vs bs js out)
    (sep : separate vs) (ad : Admits point tag pool vs) (stage : Stage (degree j) hp point tag s pool (payloads vs))
    (w : Population) (agree : Tracks (g:=degree j) hp point tag s vs w) :
    let calls := js.map (Promotion.call tag)
    let done := (SecondaryCall.run hp point tag j s calls).ret
    SecondaryCall.sumFails hp point tag j s calls=0 ∧
      ∃ cs, Laced bs cs ∧ SpanLegal w cs ∧ Tracks (g:=degree j) hp point tag done out (endPop w cs) := by
  induction st generalizing s w with
  | stop vs => exact ⟨rfl,[],.nil,trivial,agree⟩
  | @join birth z births js final old frame fresh live same selected output rank previous issued tail ih =>
    let g := degree j
    let next := fresh::frame
    let a := z.call tag
    let mid := (a.exec hp point tag j s).ret
    have nd := merged_separate old frame fresh sep same
    have ad' := merged_admits old frame fresh ad same
    have ids : retiredHandles tag z=reportHandles tag (payloads old) := by
      rw [retiredHandles,previous,List.flatMap_map];exact view_tickets tag old
    have born : reports none none z.issued.born=fresh.payloads := by rw [issued];rfl
    let bs := family old
    have one := merge_witness hp point tag s arity pos pool inj old frame fresh birth.rank same sep nd ad ad' stage w agree
    obtain ⟨zero,keep,spans,geo,tracked⟩ := one
    have m : mid=(transact hp point tag g s (reportHandles tag (payloads old)) fresh.payloads).ret := by
      change (transact hp point tag g s (retiredHandles tag z) (reports none none z.issued.born)).ret=_
      rw [ids,born]
    have first : a.fails hp point tag j s=0 := by
      change (tested hp point tag g s (retiredHandles tag z) (reports none none z.issued.born)).length=0
      rw [ids,born,zero];rfl
    have change_ : birth.change=.join (family old) birth.rank := congrArg (fun v => Change.join v birth.rank) selected
    let placed := (w.after birth.change).after (.place keep spans)
    have post : Stage g hp point tag mid pool (payloads next) := by
      rw [m]
      have ex := stage_exchange arity hp point tag s pool inj frame old [fresh] stage sep nd ad ad'
      rwa [show payloads [fresh]=fresh.payloads from List.append_nil _] at ex
    have pass : Tracks (g:=g) hp point tag mid next placed := by
      rw [m];change Tracks (g:=g) hp point tag _ next ((w.after birth.change).after _);rw [change_];exact tracked
    obtain ⟨zero',cs,lace,legal,valid⟩ := ih mid nd ad' post placed pass
    refine ⟨?_,birth.change::.place keep spans::cs,.join birth (.place _ _ lace),?_,valid⟩
    · change a.fails hp point tag j s+SecondaryCall.sumFails hp point tag j mid (js.map (Promotion.call tag))=0
      rw [first,zero']
    · rw [←change_] at geo
      exact ⟨geo.1,geo.2.1,legal⟩

end DCH.Parametric.Outer.Catalog
