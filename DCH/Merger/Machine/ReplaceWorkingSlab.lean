module

public import DCH.Merger.Machine.ReplaceChooseGuard

/-! Line 20 enters the two-phase repair with the actual registers saved
by Remove and the two clipped fingers returned by ApplyShortcuts. The
working interval is selected by the two executed guard calls. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.WorkingGuard
open PointerMachine FingerTree.Code BridgeCode Historical Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "U" => discretize T G

def choosePair : Routine R F := .seq 5 (select false) (select true)

structure Access {a b : End} (ss : Sites table a b) (loc : End→ℕ) (s : Mem) (x : ℝ) (d : Bool) : Prop where
  equality : Slot d ss loc x (s.reg (lost d))
  outward : x∈forwardZone S V G → ∃ xs,s.reg (firstRow d)=GuardSeek.head xs ∧
    GuardSeek.Thread s.heap d loc xs ∧ GuardSeek.Indexed d ss.certs ss.equalities xs x

theorem pair_runs {a b : End} (ss : Sites table a b) (loc : End→ℕ) (s : Mem)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (shown : v.old∈upperVertices (S∪V : Finset Point)) (different : v.old∉S) (cuts : ∀ h∈G,h.Local (upperClosure S) (upperClosure V))
    (bracket : a.toRight.1≤l.1 ∧ r.1≤b.toLeft.1) (left_ : Access ss loc s l.1 false) (right_ : Access ss loc s r.1 true)
    (nul : s.reg 5=.nil) (apart : (ss.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields ss.certs ss.equalities) (forwardZone S V G)) :
    ∃ (t : Mem) (p q : End) (part : ss.Local p q),choosePair.Runs s t 231 s.size ∧ t.heap=s.heap ∧
      t.reg 60=.ptr (loc p) ∧ t.reg 61=.ptr (loc q) ∧
      (∀ i : Reg,i∉([0,4,58,59,60,61] : List Reg) → t.reg i=s.reg i) ∧
      Choice false ss.certs ss.equalities l.1 v.old.1 p ∧ Choice true ss.certs ss.equalities r.1 v.old.1 q ∧
      part.live.Covers ss.selected := by
  have low := (edit.old_left_link left).2.2.1
  have high := (edit.old_right_link right).2.2.1
  have le := (owner_before false a).trans bracket.1
  have ge := bracket.2.trans (neg_le_neg_iff.mp (owner_before true b))
  have ld : l.1∈Icc a.point.1 b.point.1 := ⟨le,(low.trans high).le.trans ge⟩
  have rd : r.1∈Icc a.point.1 b.point.1 := ⟨le.trans (low.trans high).le,ge⟩
  have span := span_between (endpoint_inner a) (endpoint_inner b) ⟨le.trans low.le,high.le.trans ge⟩
  obtain ⟨inner,above⟩ := exposed_above edit left right shown different span cuts
  obtain ⟨p₀,q₀,lp,rq,_⟩ := ss.from_exposed edit left right shown different cuts ld rd
    ⟨a,List.mem_cons_self,bracket.1⟩ ⟨b,ss.last_record,bracket.2⟩
  have wings (p q : End) (hp : Choice false ss.certs ss.equalities l.1 v.old.1 p)
      (hq : Choice true ss.certs ss.equalities r.1 v.old.1 q) : Wings v S V G p.point.1 q.point.1 := by
    obtain ⟨part⟩ := ss.slice ((ss.index p).mp hp.record) ((ss.index q).mp hq.record)
      ((hp.bound low).trans (neg_lt_neg_iff.mp (hq.bound (neg_lt_neg high))))
    exact Sites.choice_wings part left right hp hq
  obtain ⟨ub,mu,upper⟩ := (brackets ((ss.index b).mpr ss.last_record)).2
  obtain ⟨lb,ml,lower⟩ := (brackets ((ss.index a).mpr List.mem_cons_self)).1
  have start_ {x d} (a : Access ss loc s x d) :
      ∃ xs,x∈forwardZone S V G → s.reg (firstRow d)=GuardSeek.head xs ∧ GuardSeek.Thread s.heap d loc xs ∧ GuardSeek.Indexed d ss.certs ss.equalities xs x := by
    by_cases inside : x∈forwardZone S V G
    · obtain ⟨xs,h⟩ := a.outward inside;exact ⟨xs,fun _ => h⟩
    · exact ⟨[],fun h => (inside h).elim⟩
  obtain ⟨xs,lstart⟩ := start_ left_
  obtain ⟨ys,rstart⟩ := start_ right_
  obtain ⟨u,p,one,keep,addr,hp⟩ := select_runs false ss loc s xs left_.equality nul low ld inner above
    ⟨a,List.mem_cons_self,bracket.1⟩ apart spacing
    (fun zone p near x hx => wings p q₀ (.outside near zone) rq x
      ⟨hx.1,hx.2.trans (low.trans (neg_lt_neg_iff.mp (rq.bound (neg_lt_neg high))))⟩ (.inl ⟨l,left,hx.2⟩))
    ⟨ub,mu,(low.trans high).le.trans (ge.trans upper)⟩ lstart
  obtain ⟨t,q,two,done_,addr',hq⟩ := select_runs true ss loc u ys ((keep.2 51 (by decide)) ▸ right_.equality)
    ((keep.2 5 (by decide)).trans nul) (neg_lt_neg high) rd inner above ⟨b,ss.last_record,neg_le_neg bracket.2⟩
    apart spacing (fun zone q near x hx => wings p q hp (.outside near zone) x
      ⟨(hp.bound low).trans (high.trans (neg_lt_neg_iff.mp hx.2)),neg_lt_neg_iff.mp hx.1⟩ (.inr ⟨r,right,neg_lt_neg_iff.mp hx.2⟩))
    ⟨lb,ml,neg_le_neg (lower.trans (le.trans (low.trans high).le))⟩ (fun zone => by
      obtain ⟨port,thread,idx⟩ := rstart zone
      exact ⟨(keep.2 57 (by decide)).trans port,keep.1 ▸ thread,idx⟩)
  obtain ⟨part⟩ := ss.slice ((ss.index p).mp hp.record) ((ss.index q).mp hq.record)
    ((hp.bound low).trans (neg_lt_neg_iff.mp (hq.bound (neg_lt_neg high))))
  have call := Routine.seq_runs 5 one two
  have size : u.size=s.size := congrArg (fun h : Storage => h.keys.card) keep.1
  refine ⟨t,p,q,part,call.mono le_rfl (by rw [size,max_self]),done_.1.trans keep.1,(done_.2 60 (by decide)).trans addr,addr',
    ?_,hp,hq,part.cover⟩
  intro i outside
  exact (done_.2 i (by simp_all [answer])).trans (keep.2 i (by simp_all [answer]))

end DCH.Merger.Physical.PaperReplace.WorkingGuard
