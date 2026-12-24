module

public import DCH.Merger.SeedStreak
import Mathlib.Tactic

/-! Initialize every streak's stored splitters in one pass through the
selected stream and one monotone traversal of the shared rank array. The
bound includes all newly stored continuation credits. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "A" => ColumnArray (UpperChain S)

def groups (B : List ColumnBand) (Q : List C) : List (ColumnBand × List C) × ℕ :=
  match B with
  | [] => ([],0)
  | b::bs =>
    let pre := readWhile (fun c : C => decide (c.origin.1≤b.1)) Q
    let part := readWhile (fun c : C => decide (c.origin.1<b.2)) pre.rest
    let tail := groups bs part.rest
    ((b,part.taken)::tail.1,pre.visits+part.visits+1+tail.2)

theorem groups_size (B : List ColumnBand) (Q : List C) :
    (groups B Q).2 ≤ Q.length+3*B.length ∧ (((groups B Q).1).map (fun g => g.2.length)).sum ≤ Q.length := by
  induction B generalizing Q with
  | nil => simp [groups]
  | cons b bs ih =>
    let pre := readWhile (fun c : C => decide (c.origin.1≤b.1)) Q
    let part := readWhile (fun c : C => decide (c.origin.1<b.2)) pre.rest
    have hp : pre.taken.length+pre.rest.length=Q.length ∧ pre.visits=pre.taken.length+1 := readWhile_cost ..
    have hk : part.taken.length+part.rest.length=pre.rest.length ∧ part.visits=part.taken.length+1 := readWhile_cost ..
    have ⟨cost,size⟩ := ih part.rest
    change pre.visits+part.visits+1+(groups bs part.rest).2 ≤ _ ∧
      part.taken.length+(((groups bs part.rest).1).map (fun g => g.2.length)).sum ≤ _
    simp only [List.length_cons]; omega

def certIn (b : ColumnBand) (c : C) := decide (b.1<c.origin.1 ∧ c.origin.1<b.2)

theorem groups_eq (B : List ColumnBand) (Q : List C) (ord : B.Pairwise (fun a b => a.2≤b.1))
    (width : ∀ b∈B, b.1≤b.2) (sorted : Q.Pairwise (fun a b => a.origin.1<b.origin.1)) :
    (groups B Q).1 = B.map fun b => (b,Q.filter (certIn b)) := by
  induction B generalizing Q with
  | nil => rfl
  | cons b bs ih =>
    let pre := readWhile (fun c : C => decide (c.origin.1≤b.1)) Q
    let part := readWhile (fun c : C => decide (c.origin.1<b.2)) pre.rest
    have hp : pre.rest = Q.filter (fun c => !decide (c.origin.1≤b.1)) := (readWhile_spec _ Q sorted (by simp; grind)).2
    have sl : pre.rest.Pairwise (fun p q => p.origin.1<q.origin.1) := hp ▸ sorted.filter _
    have hk := readWhile_spec (fun c : C => decide (c.origin.1<b.2)) pre.rest sl (by simp; grind)
    change part.taken = _ ∧ part.rest = _ at hk
    have cur : part.taken=Q.filter (certIn b) := by
      rw [hk.1,hp,List.filter_filter]
      apply List.filter_congr
      simp [certIn]; grind
    have next (d) (hd : d∈bs) : part.rest.filter (certIn d)=Q.filter (certIn d) := by
      rw [hk.2,hp,List.filter_filter,List.filter_filter]
      have order := (List.pairwise_cons.mp ord).1 _ hd
      have wd := width _ List.mem_cons_self
      apply List.filter_congr
      simp [certIn]; grind
    change (b,part.taken)::(groups bs part.rest).1 = (_,_)::_
    rw [cur,ih part.rest (List.pairwise_cons.mp ord).2 (fun x h => width _ (.tail _ h)) (hk.2 ▸ sl.filter _)]
    congr 1
    apply List.map_congr_left
    intro d h
    rw [next d h]

theorem SeedTrace.after {tab : CandidateTable S} {arr last : A} {p q : SiteEnd S T H} {sites : StoredSites p q} {n}
    (trace : SeedTrace tab arr sites last n) (valid : ∀ x∈Icc p.point.1 q.point.1, arr.Valid x)
    {x : ℝ} (prev : arr.Valid x) (after : q.point.1≤x) : last.Valid x := by
  induction trace with
  | done => exact prev
  | @step _ _ _ p q r arr cell tail _ _ ih =>
    have loc : q.point.1 ∈ Icc p.point.1 r.point.1 := ⟨cell.order,tail.order⟩
    have start : p.point.1 ∈ Icc p.point.1 r.point.1 := ⟨le_rfl,cell.order.trans tail.order⟩
    have rem {y : ℝ} (v : arr.Valid y) (h : q.point.1≤y) := tab.interval_rest arr p.point q.point cell.order (valid _ start) (valid _ loc) v h
    exact ih (fun y h => rem (valid _ ⟨cell.order.trans h.1,h.2⟩) h.1) (rem prev (tail.order.trans after)) after

inductive BandSeeds (tab : CandidateTable S) : A → List (ColumnBand × List C) → A → ℕ → ℕ → Prop
  | done (arr : A) : BandSeeds tab arr [] arr 0 0
  | step {arr next last : A} (e f : EdgeEquality S T H) (sites : StoredSites (.equality e) (.equality f))
      (keys : sites.cuts = cs.map (fun c : C => c.origin.1) ++ [f.point.1])
      (framed : sites.Framed tab) (trace : SeedTrace tab arr sites next n)
      (rest : BandSeeds tab next tail last m credit) :
      BandSeeds tab arr (((e.point.1,f.point.1),cs)::tail) last (n+m) (sites.energy+credit)

theorem seed_all (B : List ColumnBand) (Q : List C) (maximal : PointCertificate.Maximal Q.toFinset)
    (sorted : Q.Pairwise (fun a b => a.origin.1<b.origin.1)) (ordered : B.Pairwise (fun a b => a.2≤b.1))
    (regular : ∀ b∈B, Ordinary (S:=S) (T:=T) (H:=H) b)
    (tab : CandidateTable S) (arr : A) (valid : ∀ b∈B, ∀ x∈Icc b.1 b.2, arr.Valid x) :
    ∃ (last : A) (work energy : ℕ), BandSeeds tab arr (groups B Q).1 last work energy ∧
      (groups B Q).2+work+energy+seedBank last ≤ seedBank arr+36*Q.length+38*B.length := by
  have widths (b) (hb : b∈B) : b.1≤b.2 := by obtain ⟨p,q,rfl,h,_⟩ := regular _ hb; exact h.le
  have eq := groups_eq B Q ordered widths sorted
  have run : ∃ (last : A) (w v : ℕ), BandSeeds tab arr (B.map fun b => (b,Q.filter (certIn b))) last w v ∧
      w+v+seedBank last ≤ seedBank arr+35*((B.map (fun b => (Q.filter (certIn b)).length)).sum+B.length) := by
    clear eq widths
    induction B generalizing arr with
    | nil => exact ⟨arr,0,0,.done arr,by simp⟩
    | cons b B ih =>
      obtain ⟨e,f,rfl,wd,inside⟩ := regular b List.mem_cons_self
      have av := valid _ List.mem_cons_self
      obtain ⟨sites,next,n,tr,fr,keys,bound⟩ := initialize_stored_streak Q maximal sorted e f wd inside tab arr av
      obtain ⟨last,m,v,more,pay⟩ := ih (List.pairwise_cons.mp ordered).2 (fun d hd => regular d (.tail _ hd)) next
        (fun d hd x hx => tr.after av (valid d (.tail _ hd) x hx) (((List.pairwise_cons.mp ordered).1 d hd).trans hx.1))
      refine ⟨_,_,_,.step e f sites keys fr tr more,?_⟩
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      change n+sites.energy+seedBank next ≤ seedBank arr+35*((Q.filter (certIn (e.point.1,f.point.1))).length+1) at bound
      omega
  obtain ⟨last,w,v,run,cost⟩ := run
  have size := groups_size B Q
  rw [eq,List.map_map] at size
  change _ ∧ (B.map (fun b => (Q.filter (certIn b)).length)).sum ≤ Q.length at size
  exact ⟨last,w,v,eq ▸ run,by omega⟩

end DCH.Merger
