module

public import DCH.Merger.Machine.BridgeGap

/-! Run the public-splice guard test before FindBridge at a separator
between disjoint source domains. The skipped branch never scans a chain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks BypassTable
open scoped Classical

def faceGap : Code := .seq (assign (.copy 42 0)) (assign (.copy 43 1))
def gapSearch : Routine R F := .seq 5 (faceGap.code 5) findAndInstall
def installGap : Routine R F := .seq 5 (gapProbe.code 5) (.branch (.equal 18 5) (.skip R F) gapSearch)

theorem skip_gap {s u : Mem} (test : gapProbe.exec s=some u) (heap : u.heap=s.heap)
    (empty : u.reg 18=.nil) (null : u.reg 5=.nil) :
    installGap.Runs s u (gapProbe.cost+2) s.size := by
  have branch : (Comparison.equal 18 5).target u=some true := by simp [Comparison.target,empty,null]
  have done_ := Routine.branch_runs (P := Routine.skip R F) (Q := gapSearch) branch (Routine.skip_runs u)
  have sz : u.size=s.size := congrArg (fun h => h.keys.card) heap
  exact (Routine.seq_runs 5 (Script.sound _ 5 test).1 done_).mono (by omega) (by simp [sz])

private theorem saved_transport {s t : Mem} {side xs es} (saved : SavedRows s side xs es)
    (heap : t.heap=s.heap) (regs : ∀ f, t.reg (headReg side f)=s.reg (headReg side f)) :
    SavedRows t side xs es := ⟨saved.fits,saved.live,saved.sep,fun f => heap ▸ saved.rows f,
      fun f => (regs f).trans (saved.heads f)⟩

/-- Actual call from the two source headers on a horizontal gap. It pays
constant setup if the existing public edge survives. When restoration is
necessary it writes the new incoming link on the certified right locator. -/
theorem install_separated_origin {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p ∉ (I.replace d p L).points) (cut : I.visible=pre ++ p :: post)
    (gp : NoThreeCollinear (I.replace d p L).points) (rev : Bool)
    (s : Mem) {xs ys : List Cell} {a b : Cell} {lh rh}
    (left : Thread s.heap lh (xs++[a])) (right : Thread s.heap rh (b::ys))
    (lp : (xs++[a]).map Cell.point=UpperChain ((I.replace d p L).side rev).toFinset)
    (rp : (b::ys).map Cell.point=UpperChain ((I.replace d p L).side (!rev)).toFinset)
    (split : a.point.1<b.point.1) (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (lc : s.reg 1=word lo) (rc : s.reg 3=word hi) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c)
    {ls rs : List Saved} (lb : SavedRows s false (xs++[a]) ls) (rb : SavedRows s true (b::ys) rs)
    (loc : Point → ℕ) (ol : ∀ c ∈ xs++[a], read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c ∈ b::ys, read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ c ∈ b::ys, loc c.point ∈ s.heap.keys) :
    let J := I.replace d p L
    let S := (J.side rev).toFinset
    let T := (J.side (!rev)).toFinset
    ∃ e, Adjacent (upperVertices J.points) e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ T ∧
      (∀ w : Point × Point, Adjacent (upperVertices J.points) w.1 w.2 → w.1 ∈ S → w.2 ∈ T → w=e) ∧
      if Needed I J post e then
        ∃ (u : Mem) (walk : ExecutedSearch), walk.finish=e ∧ walk.UsesTable (savedPairs ls ∪ savedPairs rs) ∧
          installGap.Runs s u (gapProbe.cost+6+searchCost walk.departed.length) s.size ∧
          u.heap=setField s.heap (loc e.2) 5 (.ptr (loc e.1)) ∧ read u.heap (loc e.2) 5=some (.ptr (loc e.1)) ∧ FromEvent S T ls rs walk
      else ∃ u, installGap.Runs s u (gapProbe.cost+2) s.size ∧ u.heap=s.heap := by
  let J := I.replace d p L
  let S := (J.side rev).toFinset
  let T := (J.side (!rev)).toFinset
  have union : S ∪ T=J.points := by cases rev <;> simp [S,T,Inputs.points,Inputs.side,Finset.union_comm]
  obtain ⟨e,t,edge,el,er,unique,event,act,heap,flag,atA,atB,hold⟩ := probe_separated legal gone cut rev s
    left right lp rp (by simp) rfl split lo hi lg rg lc rc null zero lr rr lv rv
  have nt : t.reg 5=.nil := (hold _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans null
  refine ⟨e,edge,el,er,unique,?_⟩
  by_cases take : Needed I J post e
  · rw [ite_eq_left take] at flag ⊢
    let v := (t.put 0 (.ptr a.addr)).put 1 (.ptr b.addr)
    have face : faceGap.exec t=some v := by simp [faceGap,Script.exec,assign,Atom.exec,Assignment.eval,atA,atB,v,Store.put]
    have h : v.heap=s.heap := heap
    have keep {k : Reg} (k0 : k ≠ 0) (k1 : k ≠ 1) (o : k ≠ 18) (x : k ≠ 30) (y : k ≠ 31) (z : k ≠ 36)
        (a : k ≠ 42) (b : k ≠ 43) : v.reg k=s.reg k :=
      (Function.update_of_ne k1 ..).trans ((Function.update_of_ne k0 ..).trans (hold k o x y z a b))
    have same (side f) : v.reg (headReg side f)=s.reg (headReg side f) := by
      cases side <;> cases f <;> exact keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have gp' : NoThreeCollinear (S ∪ T : Finset Point) := union ▸ gp
    obtain ⟨w,u,end_,byp,run,changed,link,origin⟩ := installed_event_origin (beforeL := xs) (afterL := []) (beforeR := []) (afterR := ys)
      event (union ▸ edge) el er gp' v loc (h ▸ left) (h ▸ right) lp rp
      (saved_transport lb h (same false)) (saved_transport rb h (same true))
      (by simp [v,Store.put]) (by simp [v,Store.put])
      ((keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans lr)
      ((keep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans rr)
      (h ▸ ol) (h ▸ or_) (h ▸ alive)
    have branch : (Comparison.equal 18 5).target t=some false := by simp [Comparison.target,flag,nt]
    have go := Routine.branch_runs (P := Routine.skip R F) (Q := gapSearch) branch (Routine.seq_runs 5 (Script.sound _ 5 face).1 run)
    have total := Routine.seq_runs 5 (Script.sound _ 5 act).1 go
    have sz : t.size=s.size := congrArg (fun h => h.keys.card) heap
    exact ⟨u,w,end_,byp,total.mono (by change gapProbe.cost+1+(3+1+searchCost w.departed.length+1) ≤ _;omega)
      (by change max s.size (max t.size (max t.size t.size)) ≤ s.size; simp [sz]),h ▸ changed,link,a.point,b.point,origin,end_.symm ▸ event,end_.symm ▸ el,end_.symm ▸ er⟩
  · rw [ite_eq_right take] at flag ⊢
    exact ⟨t,skip_gap act heap flag nt,heap⟩

theorem install_separated {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p ∉ (I.replace d p L).points) (cut : I.visible=pre ++ p :: post)
    (gp : NoThreeCollinear (I.replace d p L).points) (rev : Bool)
    (s : Mem) {xs ys : List Cell} {a b : Cell} {lh rh}
    (left : Thread s.heap lh (xs++[a])) (right : Thread s.heap rh (b::ys))
    (lp : (xs++[a]).map Cell.point=UpperChain ((I.replace d p L).side rev).toFinset)
    (rp : (b::ys).map Cell.point=UpperChain ((I.replace d p L).side (!rev)).toFinset)
    (split : a.point.1<b.point.1) (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (lc : s.reg 1=word lo) (rc : s.reg 3=word hi) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c)
    {ls rs : List Saved} (lb : SavedRows s false (xs++[a]) ls) (rb : SavedRows s true (b::ys) rs)
    (loc : Point → ℕ) (ol : ∀ c ∈ xs++[a], read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c ∈ b::ys, read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ c ∈ b::ys, loc c.point ∈ s.heap.keys) :
    let J := I.replace d p L
    let S := (J.side rev).toFinset
    let T := (J.side (!rev)).toFinset
    ∃ e, Adjacent (upperVertices J.points) e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ T ∧
      (∀ w : Point × Point, Adjacent (upperVertices J.points) w.1 w.2 → w.1 ∈ S → w.2 ∈ T → w=e) ∧
      if Needed I J post e then
        ∃ (u : Mem) (walk : ExecutedSearch), walk.finish=e ∧ walk.UsesTable (savedPairs ls ∪ savedPairs rs) ∧
          installGap.Runs s u (gapProbe.cost+6+searchCost walk.departed.length) s.size ∧
          u.heap=setField s.heap (loc e.2) 5 (.ptr (loc e.1)) ∧ read u.heap (loc e.2) 5=some (.ptr (loc e.1))
      else ∃ u, installGap.Runs s u (gapProbe.cost+2) s.size ∧ u.heap=s.heap := by
  obtain ⟨e,edge,l,r,unique,action⟩ := install_separated_origin legal gone cut gp rev s left right lp rp split lo hi lg rg lc rc null zero
    lr rr lv rv lb rb loc ol or_ alive
  refine ⟨e,edge,l,r,unique,?_⟩
  split_ifs at action ⊢ with take
  · obtain ⟨u,w,finish,table,run,heap,link,_⟩ := action
    exact ⟨u,w,finish,table,run,heap,link⟩
  · exact action

end DCH.Merger.Physical.BridgeCode
