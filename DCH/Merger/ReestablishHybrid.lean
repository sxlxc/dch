module

public import DCH.Merger.ReestablishArm
import Mathlib.Tactic

/-! The joined query picks the first real pivot. Its inclusive child
slices then use the ordinary payload algorithm, whose stored splitters
and recorded events are exactly the ones included in the budget. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter OracleArray
variable {S V T : Finset Point} {G K : Finset Shortcut} {oldTable : CandidateTable V}
local notation "C" => PointCertificate T S K
local notation "D" => discretize S K
local notation "Old" => SiteEnd V S K

theorem Refines.first_call {read : ℝ → SiteInput T} {p q : C} {xs s added calls} (run : Refines read p q xs s added calls) :
    ∃ (colors : ProtectedColoring xs.length) (ord : xs.Pairwise (·<·)) (hm : s.colors.Shrinks colors),
      SiteBits read p q xs colors ∧ match (s.query ord colors hm).val with
      | .pause _ => Nonempty (TangentGap p q)
      | .split _ x _ => ∃ v : C, v.origin=(read x).p ∧ v.origin.1=x ∧ p.right.1<v.left.1 ∧ v.right.1<q.left.1 := by
  cases run with
  | suspend c bits ord hm called gap => exact ⟨c,ord,hm,bits,called ▸ gap⟩
  | select c bits ord hm v called origin key l r first second =>
    refine ⟨c,ord,hm,bits,?_⟩; rw [called]; exact ⟨v,origin,key,l,r⟩

def ResumedRepair {xs : List ℝ} (closed : SplitterJoin.Closed xs) (budget : ℕ) {p q : C} {read : ℝ→SiteInput T}
    (table : CandidateTable T) (full : Slice (SiteInput T)) : Prop :=
    let s := TreeSplitter.Closed.joined closed
    ∃ (colors : ProtectedColoring xs.length) (ord : xs.Pairwise (·<·)) (hm : s.colors.Shrinks colors),
      SiteBits read p q xs colors ∧
      let response := (s.query ord colors hm).val
      let z := (closed.split colors hm).val
      match response with
      | .pause later => ∃ state : GapState read p q, state.keys=xs ∧ HEq state.splitter later ∧
          z.inspections+z.transfers+joinedAnswerCredit response+4*full.size+4≤budget
      | .split l x r => ∃ (v : C) (i : ℕ) (inside : i<full.size)
          (left : JoinedArm table p v (full.left (i+1) inside)) (right : JoinedArm table v q (full.right (i+1) inside)),
          v.origin=(read x).p ∧ p.right.1<v.left.1 ∧ v.right.1<q.left.1 ∧ (full.get i inside).p=v.origin ∧ l.ends.size=i+1 ∧ r.ends.size=full.size-i ∧
          z.inspections+z.transfers+left.work+right.work+(left.bands.map StoredBand.credit).sum+(right.bands.map StoredBand.credit).sum ≤
            budget+21*(left.events.length+right.events.length)

def JoinedRepair {a b c d : Old} {L : Archived oldTable a b} {R : Archived oldTable c d}
    (lo : OpenBoundary L) (hi : OpenBoundary R) (fresh : List ℝ) {p q : C} {read : ℝ→SiteInput T}
    (table : CandidateTable T) (full : Slice (SiteInput T)) : Prop :=
  ResumedRepair (p:=p) (q:=q) (read:=read) (SplitterJoin.join lo.block.ends hi.block.ends fresh)
    (sliceCredit L.saved.rows+sliceCredit R.saved.rows+10*fresh.length+12) table full

theorem Refines.resume_arms {xs : List ℝ} (closed : SplitterJoin.Closed xs) {p q : C} {read : ℝ→SiteInput T}
    {added calls} (run : Refines read p q xs (.joined closed) added calls)
    (model : RoofSite T S D K p.origin.1 q.origin.1) (table : CandidateTable T) (full : Slice (SiteInput T))
    (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame table p.origin q.origin full)
    (keys : xs=siteKeys T p.origin q.origin) (site : SiteRows read p.origin q.origin xs) (budget : ℕ)
    (bank : SplitterJoin.blockPotential closed.blocks+4*full.size+20≤budget) :
    ResumedRepair (p:=p) (q:=q) (read:=read) closed budget table full := by
  let s := TreeSplitter.Closed.joined closed
  obtain ⟨colors,ord,hm,bits,first⟩ := run.first_call
  refine ⟨colors,ord,hm,bits,?_⟩
  let ans := (s.query ord colors hm).val
  let z := (closed.split colors hm).val
  have contract := (s.query ord colors hm).property
  have paid := SplitterJoin.split_potential closed colors hm
  have same := joined_public_credit closed ord colors hm
  change joinedAnswerCredit ans=SplitterJoin.replyPotential z.reply at same
  change z.inspections+z.transfers+SplitterJoin.replyPotential z.reply≤SplitterJoin.blockPotential closed.blocks+6 at paid
  rw [←same] at paid
  have items : full.items.map (fun v => v.p.1)=xs := by
    have eq := congrArg (List.map Prod.fst) rows.points
    rw [closedPart_keys] at eq
    simpa only [List.map_map,Function.comp_def] using eq.trans keys.symm
  have len : xs.length=full.size := by simpa using congrArg List.length items.symm
  dsimp only
  cases said : (s.query ord colors hm).val with
  | pause later =>
    rw [said] at contract
    dsimp only [s] at said
    rw [said] at first
    obtain ⟨same,all⟩ := contract
    refine ⟨⟨xs,later,site,same ▸ bits,same ▸ all,first⟩,rfl,HEq.rfl,?_⟩
    change z.inspections+z.transfers+joinedAnswerCredit (.pause later)+4*full.size+4 ≤ _
    change z.inspections+z.transfers+joinedAnswerCredit (s.query ord colors hm).val ≤ _ at paid
    rw [said] at paid
    omega
  | split l x r =>
    rw [said] at contract
    dsimp only [s] at said
    rw [said] at first
    change z.inspections+z.transfers+joinedAnswerCredit (s.query ord colors hm).val≤_ at paid
    rw [said] at paid
    obtain ⟨i,found,hl,hr,tip,_⟩ := contract
    obtain ⟨v,org,key,sepL,sepR⟩ := first
    obtain ⟨pos,lim⟩ := found.real
    change i≤xs.length at lim
    cases i with
    | zero => omega
    | succ j =>
      have live : j<xs.length := by omega
      have inside : j<full.size := len ▸ live
      have atKey : xs[j]=x := by
        rw [hl,List.take_succ_eq_append_getElem live,List.getLast?_append] at tip
        simpa using tip
      have word : (full.get j inside).p.1=x := by
        have h : (full.items.map (fun w => w.p.1))[j]'(by simpa using inside)=xs[j] := by simp [items]
        rw [←full.atIndex j inside]
        simpa only [List.getElem_map] using h.trans atKey
      have point := upperVertex_x_injective (full.get j inside).ray.vertex v.rays.vertex (word.trans key.symm)
      obtain ⟨rl,rr⟩ := rows.split inside
      obtain ⟨fl,fr⟩ := frame.ssplit j inside
      rw [point] at rl rr fl fr
      have lv := p.origin_mem.2.trans_lt (sepL.trans_le v.origin_mem.1)
      have rv := v.origin_mem.2.trans_lt (sepR.trans_le q.origin_mem.1)
      have weak := run.polarity model
      obtain ⟨left⟩ := JoinedArm.build rl fl sepL (model.restrict le_rfl rv.le) (fun y h => weak y ⟨h.1,h.2.trans rv.le⟩)
      obtain ⟨right⟩ := JoinedArm.build rr fr sepR (model.restrict lv.le le_rfl) (fun y h => weak y ⟨lv.le.trans h.1,h.2⟩)
      have lsize : l.ends.size=j+1 := l.ends.size_ok.trans (by change l.items.length=_; rw [hl,List.length_take,Nat.min_eq_left lim])
      have rsize : r.ends.size=full.size-j := r.ends.size_ok.trans (by change r.items.length=_; rw [hr,List.length_drop,Nat.succ_sub_one,len])
      refine ⟨v,j,inside,left,right,org,sepL,sepR,point,lsize,rsize,?_⟩
      change z.inspections+z.transfers+left.work+right.work+(left.bands.map StoredBand.credit).sum+(right.bands.map StoredBand.credit).sum ≤ _
      simp only [joinedAnswerCredit,lsize,rsize] at paid
      have lcost := left.charge
      have rcost := right.charge
      have lsz : (full.left (j+1) inside).size=j+1 := by simp [Slice.left]
      have rsz : (full.right (j+1) inside).size=full.size-j := by simp [Slice.right]
      simp only [sliceCredit,Slice.credit,lsz,rsz] at lcost rcost ⊢
      omega

theorem Refines.joined_arms {a b c d : Old} {L : Archived oldTable a b} {R : Archived oldTable c d}
    (lo : OpenBoundary L) (hi : OpenBoundary R) (fresh : List ℝ) {p q : C} {read : ℝ→SiteInput T}
    {added calls} (run : Refines read p q (lo.block.items++fresh++hi.block.items) (TreeSplitter.join lo.block hi.block fresh) added calls)
    (model : RoofSite T S D K p.origin.1 q.origin.1) (table : CandidateTable T) (full : Slice (SiteInput T))
    (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame table p.origin q.origin full)
    (keys : lo.block.items++fresh++hi.block.items=siteKeys T p.origin q.origin)
    (site : SiteRows read p.origin q.origin (lo.block.items++fresh++hi.block.items)) :
    JoinedRepair (p:=p) (q:=q) (read:=read) lo hi fresh table full := by
  let xs := lo.block.items++fresh++hi.block.items
  have len : full.size=L.saved.rows.size+fresh.length+R.saved.rows.size := by
    have eq := congrArg List.length ((congrArg (List.map Prod.fst) rows.points).trans ((closedPart_keys T p.origin q.origin).trans keys.symm))
    simp only [List.length_map,Slice.length_items,List.length_append] at eq
    rw [←lo.size,←hi.size,lo.block.ends.size_ok,hi.block.ends.size_ok]
    exact eq
  apply run.resume_arms _ model table full rows frame keys site
  change SplitArray.potential lo.block.ends.size+SplitArray.potential hi.block.ends.size+6*fresh.length+4*full.size+20≤_
  rw [lo.size,hi.size]
  unfold sliceCredit Slice.credit
  omega

end DCH.Merger
