module

public import DCH.Merger.Machine.ReplaceSeparatedResult

/-! Full public Replace on horizontally separated source domains. The
caller supplies an ordinary legal edit. The program tests the pivot,
chooses the right call, returns its ordered report, and reestablishes
the same resident image used by creation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

def separatedCallConstant := separatedConstant+53

theorem entry_of_public {W : Routine Width F} (s : W.machine.State) (a : ℕ) (L : List Point) (reuse : Point→Option ℕ)
    {res : CallResult (wideInterface W).machine.State}
    (ev : let p := (wideInterface W).marshalUsing s reuse L
          (wideInterface W).evaluates ((wideInterface W).start p.state W.first (.ptr a) p.head) res) :
    (wideInterface W).evaluates (W.state W.first (wideEntry W s a L reuse)) res := ev

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem removed_after_test (W : Routine Width F) (s : W.machine.State) (d : Bool) (I : Inputs) (p : Point) (L : List Point)
    (A B : List Cell) (loc : Point→ℕ) (room : Point→Bool→ℕ) (img : GapCreate.Image s.heap I A B loc room)
    (capacity : s.heap.keys.card≤5*(I.left.length+I.right.length)+3) {g : Bool} (split : Separated (I.side g).toFinset (I.side (!g)).toFinset)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points) (legal : LegalReplace I d p L)
    (reuse : Point→Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i)
    (gone : p∉(I.replace d p L).points) (m : WorkingStore) (heap : m.heap=(wideEntry W s (loc p) L reuse).heap)
    (p0 : m.reg 0=.ptr (loc p)) (p1 : m.reg 1=((wideInterface W).marshalUsing s reuse L).head) :
    let D := separatedRemove d
    let J := I.replace d p L
    ∃res : CallResult (wideInterface D).machine.State,(wideInterface D).evaluates (D.state D.first m) res ∧
      SeparatedPost res.state.heap I J d p A B loc ((wideInterface W).marshalUsing s reuse L).bases res.output ∧
      res.time+gapPotential J≤gapPotential I+separatedConstant*(1+L.length+res.output.length) ∧
      res.peak≤s.heap.keys.card+5*L.length+4+(I.report J).length := by
  let D := separatedRemove d
  let z := D.state D.first ⟨m.reg,s.heap⟩
  have same := marshal_wide_wide W D s z rfl reuse L
  have entry := restart_wide W D s (loc p) L reuse m heap p0 p1
  obtain ⟨⟨res,ev⟩,correct⟩ := separated_remove d z I p L A B loc room img capacity split oldGP newGP legal gone reuse policy
  obtain ⟨A',B',tab,room',newImg,_,_,bases,id,out,time,peak,amount⟩ := correct res ev
  have initial := entry_of_public (W:=D) z (loc p) L reuse ev
  have local_ := (congrArg (fun v => (wideInterface D).evaluates (D.state D.first v) res) entry).mp initial
  exact ⟨res,local_,⟨⟨A',B',tab.locate,room',newImg,same.2.2 ▸ bases,id,out⟩,amount⟩,time,peak⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem separated_replace (d : Bool) (s : (separatedReplace d).machine.State) (I : Inputs) (p : Point) (L : List Point)
    (A B : List Cell) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (img : GapCreate.Image s.heap I A B loc room) (capacity : s.heap.keys.card≤5*(I.left.length+I.right.length)+3)
    {g : Bool} (split : Separated (I.side g).toFinset (I.side (!g)).toFinset)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (legal : LegalReplace I d p L) (reuse : Point→Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i) :
    let W := separatedReplace d
    let abi := wideInterface W
    let pack := abi.marshalUsing s reuse L
    let start := abi.start pack.state W.first (.ptr (loc p)) pack.head
    let J := I.replace d p L
    (∃out,abi.evaluates start out) ∧ ∀out,abi.evaluates start out →
      ∃(A' B' : List Cell) (tab : LocatorTable) (rooms : Point→Bool→ℕ),GapCreate.Image out.state.heap J A' B' tab.locate rooms ∧
        tab.Valid J ∧ (∀q∈J.visible,abi.read out.state (tab.locate q)=some q) ∧
        (basesOf A B).update (basesOf A' B') I d p pack.bases ∧ (∀q∈I.visible,q∈J.visible → tab.locate q=loc q) ∧
        out.output=(I.report J).map tab.locate ∧ out.time+gapPotential J≤gapPotential I+separatedCallConstant*(1+L.length+out.output.length) ∧
        out.peak≤s.heap.keys.card+5*L.length+4+(I.report J).length ∧ out.state.heap.keys.card≤5*(J.left.length+J.right.length)+3 := by
  let W := separatedReplace d
  let K := liftRoutine (GapCreate.retain d)
  let D := separatedRemove d
  let J := I.replace d p L
  let origin := wideEntry W s (loc p) L reuse
  let pack := (wideInterface W).marshalUsing s reuse L
  obtain ⟨m,checked,heap,p0,p1,flag,rank⟩ := public_test W s img d p L legal oldGP split reuse policy
  have live : m.size=origin.size := congrArg (fun h : Storage => h.keys.card) heap
  have done_ (b : Bool) (choose : (Comparison.equal 0 2).target m=some b)
      (res : CallResult (wideInterface (if b then K else D)).machine.State)
      (ev : (wideInterface (if b then K else D)).evaluates ((if b then K else D).state (if b then K else D).first m) res)
      (post : SeparatedPost res.state.heap I J d p A B loc pack.bases res.output)
      (tm : res.time+gapPotential J≤gapPotential I+(separatedConstant+39)*(1+L.length+res.output.length))
      (pk : res.peak≤s.heap.keys.card+5*L.length+4+(I.report J).length) :
      ∃out : CallResult (wideInterface W).machine.State,(wideInterface W).evaluates (W.state W.first origin) out ∧
        SeparatedPost out.state.heap I J d p A B loc pack.bases out.output ∧
        out.time+gapPotential J≤gapPotential I+separatedCallConstant*(1+L.length+out.output.length) ∧
        out.peak≤s.heap.keys.card+5*L.length+4+(I.report J).length := by
    obtain ⟨out,all_,same,returned,time,peak⟩ := merge_evaluation (Q:=K) (U:=D) checked choose ev
    refine ⟨out,all_,same ▸ returned ▸ post,?_,?_⟩
    · rw [same];unfold separatedCallConstant
      rw [Nat.add_mul] at tm ⊢;omega
    · change out.peak≤max origin.size (max m.size res.peak) at peak
      change origin.size≤s.heap.keys.card+2*L.length at rank
      exact peak.trans (max_le (by omega) (max_le (by omega) pk))
  obtain ⟨_,_,_,_,_,old,_⟩ := img.public_.table
  have execute : ∃out : CallResult (wideInterface W).machine.State,(wideInterface W).evaluates (W.state W.first origin) out ∧
      SeparatedPost out.state.heap I J d p A B loc pack.bases out.output ∧
      out.time+gapPotential J≤gapPotential I+separatedCallConstant*(1+L.length+out.output.length) ∧
      out.peak≤s.heap.keys.card+5*L.length+4+(I.report J).length := by
    by_cases kept : p∈L
    · have take_ : (Comparison.equal 0 2).target m=some true := by simp [Comparison.target,p0,flag,kept]
      let P := GapCreate.retain d
      let z := P.state P.first (smallMemory (W.memory s))
      have abi := marshal_banks P W z s rfl reuse L
      obtain ⟨t,A',B',run,nil_,newImg,update,_,empty,size,limit⟩ :=
        GapCreate.retain_after_guard P z img d p L legal kept (GapCreate.split_exclusive split) reuse policy (smallMemory m)
          (heap.trans abi.1.symm) p0 (p1.trans abi.2.1.symm)
      let inner : Reg→Word := (m.base (K:=R+R)).extra (R:=R)
      let outer : Fin (R+R)→Word := m.extra (R:=R+R)
      have native := lift_routine run inner outer
      simp only [inner,outer,smallMemory,Store.extend_base] at native
      obtain ⟨res,ev,output,h,tm,pk⟩ := empty_evaluation native nil_
      have unchanged : J=I := (congrArg (I.replace d p) (Solo.retain_one old.legal legal kept)).trans (Retained.unchanged I d p)
      have ready : SeparatedPost res.state.heap I J d p A B loc pack.bases res.output := by
        refine ⟨⟨A',B',loc,room,h ▸ newImg,abi.2.2 ▸ update,fun _ _ _ => rfl,by rw [output,empty,List.map_nil]⟩,?_⟩
        have sz : res.state.heap.keys.card=s.heap.keys.card := (congrArg (fun x : Storage => x.keys.card) h).trans size
        exact sz.le.trans (unchanged ▸ capacity)
      apply done_ true take_ res ev ready
      · rw [unchanged,Nat.add_mul];omega
      · change res.peak≤(smallMemory m).size at pk
        change (smallMemory m).size≤s.heap.keys.card+2 at limit;omega
    · have skip : (Comparison.equal 0 2).target m=some false := by simp [Comparison.target,p0,flag,kept]
      obtain ⟨res,ev,ret,time,space⟩ := removed_after_test W s d I p L A B loc room img capacity split oldGP newGP legal reuse policy
        (absent_pivot old.legal legal (GapCreate.split_exclusive split) kept) m heap p0 p1
      apply done_ false skip res ev ret _ space
      exact time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right separatedConstant 39)) _)
  obtain ⟨res,run,post,time,peak⟩ := execute
  have full := wide_start_eval W s (loc p) L reuse run
  refine ⟨⟨_,full⟩,fun other ev => ?_⟩
  obtain rfl := Program.evaluation_unique full ev
  obtain ⟨A',B',tab,room',rep,valid,read_,bases,stable,report⟩ := post.public_table (W:=W)
  exact ⟨A',B',tab,room',rep,valid,read_,bases,stable,report,time,peak,post.live⟩

end DCH.Merger.Physical.PaperReplace
