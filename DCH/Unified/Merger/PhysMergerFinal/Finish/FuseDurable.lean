module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseFocus
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open CreateShortcuts Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


variable {p q r : SiteEnd S T H} {tab : CandidateTable S} {s : Sites tab p q}

variable {j : Job} {w : SiteData}

local notation "region" => clippedRegion (upperClosure T)

/-- The same descriptor remains a legal gap whenever all named markers
still lie on the facing frontier. -/
structure Durable (τ : Params) (E : Finset Point) (j : Job) (m : MarkerGap S T H) : Prop where
  details : Details τ j m
  order : m.lo.1 ≤ m.hi.1
  renew : ∀ {N : Finset Shortcut}, Historical.Preserves S T H N E →
    ∃ u : MarkerGap S T N, u.lo = m.lo ∧ u.hi = m.hi ∧ Details τ j u

def DurableList (τ : Params) (E : Finset Point) (js : List Job) (gs : List (MarkerGap S T H)) :=
  ∃ ms : List (MarkerGap S T H), List.Forall₂ (Durable τ E) js ms ∧
    ms.flatMap MarkerSchedule.emit = gs

theorem DurableList.covers (hit : DurableList τ E js gs) : Covers τ js gs := by
  obtain ⟨ms,valid,eq⟩ := hit
  exact ⟨ms,valid.imp (fun _ _ v => ⟨v.details,v.order⟩),eq⟩

theorem DurableList.nil : DurableList τ E [] ([] : List (MarkerGap S T H)) := ⟨[],.nil,rfl⟩

theorem Durable.single (d : Durable τ E j m) :
    DurableList τ E [j] (MarkerSchedule.emit m) :=
  ⟨[m],.cons d .nil,by simp⟩

theorem DurableList.append {ps qs : List Job} {ys : List (MarkerGap S T H)}
    (a : DurableList τ E ps gs) (b : DurableList τ E qs ys) :
    DurableList τ E (ps ++ qs) (gs ++ ys) := by
  obtain ⟨ms,h,rfl⟩ := a
  obtain ⟨ns,k,rfl⟩ := b
  refine ⟨ms ++ ns,?_,List.flatMap_append⟩
  induction h with
  | nil => exact k
  | cons head _ tail => exact .cons head tail

theorem Durable.recast (d : Durable τ E j m) (eq : region K = region H)
    (old : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)) :
    Durable τ E j (MarkerSchedule.recast eq m) := by
  refine ⟨d.details.recast eq,d.order,?_⟩
  intro N keep
  exact d.renew ⟨old,keep.active,keep.apart,fun p mp a => keep.contacts p mp (eq.symm ▸ a)⟩

theorem DurableList.recast (hit : DurableList τ E js gs) (eq : region K = region H)
    (old : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)) :
    DurableList τ E js (gs.map (MarkerSchedule.recast eq)) := by
  obtain ⟨ms,a,rfl⟩ := hit
  refine ⟨ms.map (MarkerSchedule.recast eq),?_,?_⟩
  · induction a with
    | nil => exact .nil
    | cons head _ tail => exact .cons (head.recast eq old) tail
  clear a
  induction ms with
  | nil => rfl
  | cons a as ih =>
    have emit : MarkerSchedule.emit (MarkerSchedule.recast eq a) =
        (MarkerSchedule.emit a).map (MarkerSchedule.recast eq) := by
      by_cases h : a.lo.1 < a.hi.1 <;> simp [MarkerSchedule.emit,MarkerSchedule.recast,h]
    rw [List.map_cons,List.flatMap_cons,ih,List.flatMap_cons,List.map_append,emit]

theorem durable_extra (full : Bracketed s) (sub : s.markerSet ⊆ E)
    (mark : w.hi.matches τ true p)
    (fit : List.Forall₂ (History.Corresponds τ) (Exchange.inside s) ss) :
    DurableList τ E (extra w ss) (afterHead s) := by
  have startMark := Preserves.head s sub
  cases s with
  | done => cases fit;exact DurableList.nil
  | @step p q r cell rest =>
    change DurableList τ E _ p.own
    cases p with
    | equality e =>
      have no : w.hi.kind = .equality := mark.1
      cases ss <;> simpa [extra,no,SiteEnd.own] using
        (DurableList.nil (E:=E) (S:=S) (T:=T) (H:=H) (τ:=τ))
    | selected c =>
      cases cell with
      | forward _ _ archive sound width =>
        cases fit with
        | @cons _ z _ _ start _ =>
          have yes : w.hi.kind = .established := mark.1
          rw [extra,ite_eq_left yes]
          let m : MarkerGap S T H := ⟨c.left,c.right,.point c⟩
          have place (u) (mu : u ∈ (SiteEnd.selected c).marks) :
              u ∈ (Sites.step (.forward _ _ archive sound width) rest).markerSet :=
            Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr List.mem_cons_self,mu⟩
          have span := full.span (place _ (SiteEnd.selected c).exit_mem.1)
            (place _ (SiteEnd.selected c).exit_mem.2)
          apply Durable.single (m:=m)
          refine ⟨⟨⟨_,mark,rfl⟩,⟨_,start.low,rfl⟩,span⟩,c.origin_mem.1.trans c.origin_mem.2,?_⟩
          intro N keep
          let y := keep.selected c startMark
          exact ⟨⟨y.left,y.right,.point y⟩,rfl,rfl,
            ⟨.selected y,mark,rfl⟩,⟨.selected y,start.low,rfl⟩,span⟩

theorem durable_between {a : Archived tab p q}
    (sound : Nonempty (SlabWitness S T H p.toRight q.toLeft))
    (mp : p.marks ⊆ E) (mq : q.marks ⊆ E)
    (lo : w.lo.matches τ false p) (hi : w.hi.matches τ true q)
    (span : ∃ a ∈ T, ∃ b ∈ T, a.1 < p.toRight.1 ∧ q.toLeft.1 < b.1) :
    Durable τ E (inside w) (⟨p.toRight,q.toLeft,sound.some⟩ : MarkerGap S T H) := by
  refine ⟨⟨⟨_,lo,rfl⟩,⟨_,hi,rfl⟩,span⟩,p.exits_ordered q a.valid.2.1,?_⟩
  intro N keep
  let f := keep.saved mp mq a
  have wit := SiteEnd.covered_gap _ _ f.valid.2.1
    (f.valid.1.search_covered f.valid.2.2.1 f.valid.2.2.2)
  exact ⟨⟨_,_,wit.some⟩,keep.right mp,keep.left mq,
    ⟨_,Border.cut_bound keep mp lo,rfl⟩,⟨_,Border.cut_bound keep mq hi,rfl⟩,
    by dsimp only;rw [keep.right,keep.left];exact span⟩

theorem durable_jobs (s : Sites tab p q) (full : Bracketed s) (sub : s.markerSet ⊆ E)
    (fit : List.Forall₂ (History.Corresponds τ) (Exchange.inside s) ss) :
    DurableList τ E (jobs ss) (coreGaps s) := by
  induction s generalizing ss with
  | done => cases fit;exact DurableList.nil
  | @step i j k cell rest ih =>
    have bounds := full.tail
    have moreMarks := Preserves.more sub
    have one := Preserves.head _ sub
    have two := Preserves.head rest moreMarks
    rw [afterHead_step]
    cases cell with
    | reverse =>
      have empty : afterHead rest = [] := by cases rest <;> rfl
      rw [empty,List.nil_append]
      exact ih bounds moreMarks fit
    | forward _ _ a sound width =>
      cases fit with
      | @cons _ z _ _ first more =>
        have span := full.span
          (Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr List.mem_cons_self,i.exit_mem.2⟩)
          (Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr
            (List.mem_cons_of_mem _ List.mem_cons_self),j.exit_mem.1⟩)
        exact (durable_between (a:=a) sound.1 one two first.low first.high span).single.append
          ((durable_extra bounds moreMarks first.high more).append (ih bounds moreMarks more))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
