module

public import DCH.JoinDelete.ForkRemove
import Mathlib.Tactic

/-! An ordinary internal fork returns through its parent's stable occurrence.
It commits the initial pivot at the fork, cleans the installed interval,
and copies just the surviving packet to separately owned parent shells. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

/-- The retired pivot stays available while the loop processes subsequent
raw erasures in the same interval. The header keeps this continuation in
field seven. The unchanged predecessor bounds the eventual packet copy. -/
structure Active (d : Directory) (node : ℕ) (pre post : List Cell) (v : Cell) (h : Storage)
    (s : TraversalState σ) : Prop where
  pivot : FingerTree.Code.read h node 7=some (.ptr v.addr)
  guard_ : FingerTree.Code.read h node 6=some (ptr (headAddr post))
  predecessor : FingerTree.Code.read h v.addr 8=some (ptr (lastAddr pre))
  detached : Detached d h v.point v.addr
  count : FingerTree.Code.read h node 2=some (.scalar (UpperChain s.store).length)
  segment : ∃ xs,Thread h node (pre++xs++post) ∧ (pre++xs++post).map Cell.point=UpperChain s.store ∧
    ∀ c∈xs,c.base=d.base c.point

def commit : Code := ops [.write 9 6 3,.write 9 7 6,.assignment (.copy 0 10),.assignment (.copy 3 11),.assignment (.copy 9 12)]
def copyArgs : Code := .seq (ops [.read 12 7 15,.read 15 8 1,.assignment (.clear 3)])
  (.branch (.equal 10 3) (assign (.copy 12 9)) (assign (.copy 10 9)))
def oldSlot : Code := assign (.copy 15 2)
def returnPacket : Routine 16 9 := .seq 0 (copyArgs.code 0) (.seq 0 (PacketCopy.program.bank 6) (oldSlot.code 0))
def returnMode (send : Bool) : Routine 16 9 := if send then returnPacket else (load 12 7 2 : Code).code 0
def finishMode (send : Bool) (E : Routine 16 9) : Routine 16 9 :=
  .seq 0 (commit.code 0) (.seq 0 (TombstoneFlush.program E) (returnMode send))
def checkedMode (send : Bool) (Q : Bool→Routine 16 9) (M : Bool→Routine 10 9) (E : Routine 16 9) : Routine 16 9 :=
  .seq 0 (rawProgram Q M) (finishMode send E)
def checked := checkedMode true

private theorem return_runs {d : Directory} (m : Mem) (node : ℕ) (pre post xs : List Cell) (v : Cell)
    (physical : Thread m.heap node (pre++xs++post)) (bases : ∀ c∈xs,c.base=d.base c.point)
    (root : m.reg 12=.ptr node) (right : m.reg 10=ptr (headAddr post))
    (stored : FingerTree.Code.read m.heap node 7=some (.ptr v.addr))
    (previous : FingerTree.Code.read m.heap v.addr 8=some (ptr (lastAddr pre))) :
    ∃ n, returnPacket.Runs m n (8*xs.length+18) (m.size+xs.length) ∧
      Packet d n.heap (xs.map Cell.point) (n.reg 0) ∧ n.reg 2=.ptr v.addr ∧ Extends m.heap n.heap ∧ n.reg 12=.ptr node ∧ PacketCopy.FreshPacket d m.heap n.heap (xs.map Cell.point) (n.reg 0) := by
  obtain ⟨hdr,hl,record⟩ := fetch stored
  obtain ⟨row,lk,pred⟩ := fetch previous
  let z := ((m.put 15 (.ptr v.addr)).put 1 (ptr (lastAddr pre))).put 3 .nil
  let addr := (headAddr post).getD node
  let w := z.put 9 (.ptr addr)
  have args : copyArgs.exec m=some w := by
    cases eq : headAddr post <;> simp [copyArgs,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,assign,z,w,
      addr,hl,record,lk,pred,root,right,eq,ptr,Store.put,Function.update]
  obtain ⟨k,_,copy,allocated,_,packet,_,fresh⟩ := PacketCopy.from_thread_owned (Store.base (K:=6) w) d node pre xs post physical
    bases (by simp [w,addr,Store.base,Store.put]) (by simp [w,z,Store.base,Store.put,Function.update])
  let u := k.extend (Store.extra (R:=10) (K:=6) w)
  have out := PacketCopy.program.bank_runs (Store.extra (R:=10) (K:=6) w) copy
  rw [Store.extend_base] at out
  let n := u.put 2 (.ptr v.addr)
  have ret : oldSlot.exec u=some n := rfl
  have size : u.size≤m.size+xs.length := copy.output_size
  refine ⟨n,(Routine.seq_runs 0 (copyArgs.sound 0 args).1 (Routine.seq_runs 0 out (oldSlot.sound 0 ret).1)).mono ?_ ?_,?_,
    by simp [n,Store.put],(fun _ _ ok => allocated.lookup ok),root,?fresh⟩
  case fresh =>
    change PacketCopy.FreshPacket d m.heap k.heap _ (n.reg 0)
    rw [show n.reg 0=k.reg 0 from by simp [n,Store.put,Function.update];rfl];exact fresh
  · change 9+1+(8*xs.length+6+1+1)≤_;omega
  · change max m.size (max (m.size+xs.length) u.size)≤_;omega
  · change Packet d k.heap _ (n.reg 0)
    rw [show n.reg 0=k.reg 0 from by simp [n,Store.put,Function.update];rfl];exact packet

private theorem returnMode_runs {d : Directory} (send : Bool) (m : Mem) (node : ℕ) (pre post xs : List Cell) (v : Cell)
    (physical : Thread m.heap node (pre++xs++post)) (bases : ∀ c∈xs,c.base=d.base c.point)
    (root : m.reg 12=.ptr node) (right : m.reg 10=ptr (headAddr post))
    (stored : FingerTree.Code.read m.heap node 7=some (.ptr v.addr))
    (previous : FingerTree.Code.read m.heap v.addr 8=some (ptr (lastAddr pre))) :
    ∃ n,(returnMode send).Runs m n (8*xs.length+18) (if send then m.size+xs.length else m.size) ∧
      (send=true → Packet d n.heap (xs.map Cell.point) (n.reg 0)) ∧ n.reg 2=.ptr v.addr ∧ Extends m.heap n.heap ∧ n.reg 12=.ptr node ∧
      (send=true → PacketCopy.FreshPacket d m.heap n.heap (xs.map Cell.point) (n.reg 0)) := by
  cases send with
  | true =>
    obtain ⟨n,go,packet,ret,ext,where_,fresh⟩ := return_runs m node pre post xs v physical bases root right stored previous
    exact ⟨n,go,fun _ => packet,ret,ext,where_,fun _ => fresh⟩
  | false =>
    obtain ⟨row,lk,slot⟩ := fetch stored
    have set_ : (load 12 7 2 : Code).exec m=some (m.put 2 (.ptr v.addr)) := by simp [load,Script.exec,Atom.exec,root,lk,slot]
    exact ⟨_,((load 12 7 2 : Code).sound 0 set_).1.mono (by change 1≤_;omega) le_rfl,by simp,by simp [Store.put],
      fun _ _ yes => yes,root,by simp⟩

/-- The first raw call and the cleanup of its exposed interval took place
in this order in the actual execution. Additional certificates attached
to each cascade step can be folded along this trace. -/
def History (forest : Storage→TraversalState σ→Prop) (step cert : PhysicalStep σ) (live : Point→Bool)
    (a b : TraversalState σ) (p : Point) (out : List Point) :=
  ∃ t visits deaths generated, (∃ h,forest h t) ∧ step a p t (newlyVisible a.store t.store) ∧
    CleanRun (fun a p b L => step a p b L ∧ cert a p b L) live t (newlyVisible a.store t.store) [] b out.reverse visits deaths generated

/-- The complete ordinary-fork call. The cascade uses single raw deletions
of newly exposed tombstones at this same fork. Its cleaned packet is charged
to the accumulated merger units, and every packet cell is distinct from
the resident child's threaded hull. -/
theorem checked_mode_history {σ Q M E} {ops : Operations σ} {left right d live rep cap}
    (send : Bool) (native : Replace M ops d rep cap) {m side c sibling time units cache loc v node childNode below dir pre post tag}
    (site : Site Q left right d live rep cap m side c sibling time units cache loc v node childNode below dir pre post tag)
    (forest : Storage→TraversalState σ→Prop)
    (reopen : ∀ b h, Replaced rep d side sibling dir node pre post v
      ⟨forkAt side c sibling cache loc,time,units⟩ b h → forest (setField (setField h node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ h k b,Extends h k → forest h b → forest k b)
    (cert : PhysicalStep σ)
    (again : TombstoneFlush.Raw E (fun a p b L => PathRun ops left right a p b L ∧ cert a p b L) (fun h b => forest h b ∧ Active d node pre post v h b)
      d live clock cap node (pre.map Cell.point) (post.map Cell.point) (ptr (headAddr post))) (l r : Form)
    (packetCap : TraversalState σ → ℕ)
    (room : ∀ (k : Mem) b, forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤packetCap b) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ n b, (checkedMode send Q M E).Runs m n (clock b-clock a-60) (max cap (if send then packetCap b else cap)) ∧
      clock a≤clock b ∧ CheckedRun ops live (.branch false l r) left right a v.point b (newlyVisible a.store b.store) ∧
      Removal live a.store b.store v.point ∧ (∀ p∈newlyVisible a.store b.store,live p=true) ∧
      (send=true → Packet d n.heap (newlyVisible a.store b.store) (n.reg 0)) ∧ n.reg 2=.ptr v.addr ∧ forest n.heap b ∧ Detached d n.heap v.point v.addr ∧
      n.reg 12=.ptr node ∧ FingerTree.Code.read n.heap node 2=some (.scalar (UpperChain b.store).length) ∧
      60≤clock b-clock a ∧
      (∃ h,forest h b ∧ Extends h n.heap ∧ (send=true → PacketCopy.FreshPacket d h n.heap (newlyVisible a.store b.store) (n.reg 0))) ∧
      History forest (PathRun ops left right) cert live a b v.point (newlyVisible a.store b.store) := by
  dsimp only
  let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
  obtain ⟨u,t,ticks,initial,early,fee,done_,physicalState⟩ := rawProgram_runs native site
  obtain ⟨xs,th,pts,_,bases⟩ := done_.level
  have before : UpperChain a.store=pre.map Cell.point++v.point::post.map Cell.point := by
    simpa only [a,TraversalState.store,forkAt_store] using site.order
  have order := done_.removed.splice before
  obtain ⟨row,lk,_⟩ := fetch th.forward.1
  let h6 := u.heap.insert node (Function.update row 6 (ptr (headAddr post)))
  let h := h6.insert node (Function.update (Function.update row 6 (ptr (headAddr post))) 7 (.ptr v.addr))
  let z : Mem := ⟨(((u.put 10 (u.reg 0)).put 11 (ptr (headAddr post))).put 12 (.ptr node)).reg,h⟩
  have put : commit.exec u=some z := by
    simp [commit,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,done_.root,done_.retired,done_.guard_,lk,z,h,h6,Store.put,Function.update]
  have fr6 : Preserves u.heap h6 6 := .edit lk ..
  have fr : Preserves h6 h 7 := .edit (Finmap.lookup_insert ..) ..
  have th6 : Thread h6 node (pre++xs++post) := ⟨th.forward.copy (fun _ _ => fr6.2 _ 1 (by decide)),th.backward.copy
    (fun _ _ => fr6.2 _ 8 (by decide)),th.unique,fr6.chain (by decide) (by decide) (by decide) th.cells⟩
  have held : Active d node pre post v h t :=
    ⟨by simp [FingerTree.Code.read,h],by simp [FingerTree.Code.read,h,Function.update],
      (fr.2 _ 8 (by decide)).trans ((fr6.2 _ 8 (by decide)).trans done_.predecessor),
      (done_.detached.preserve fr6 (by decide) (by decide) (by decide)).preserve fr (by decide) (by decide) (by decide),
      (fr.2 _ 2 (by decide)).trans ((fr6.2 _ 2 (by decide)).trans done_.count),xs,
      ⟨th6.forward.copy (fun _ _ => fr.2 _ 1 (by decide)),th6.backward.copy (fun _ _ => fr.2 _ 8 (by decide)),
        th6.unique,fr.chain (by decide) (by decide) (by decide) th6.cells⟩,by simpa [pts] using order.symm,bases⟩
  have valid : forest h t := by
    simpa [setField,lk,h,h6] using reopen t u.heap physicalState
  have zSize : z.size=u.size := congrArg Finset.card (fr6.1.trans fr.1).symm
  obtain ⟨k,b,answer,visits,deaths,generated,work,flush,charge,mon,state,guard_,root,trace,_,sorted,alive,sub,keep⟩ :=
    TombstoneFlush.program_runs z t (pre.map Cell.point) (post.map Cell.point) _ _ again ⟨valid,held⟩ (zSize ▸ initial.output_size)
      order (TombstoneFlush.Span.preserve fr (by decide) (TombstoneFlush.Span.preserve fr6 (by decide) done_.span)) (by simp [z,Store.put,Function.update]) (by simp [z,Store.put])
  obtain ⟨shr,same⟩ := done_.removed.after_clean before sorted sub keep
  obtain ⟨segment,physical,values,owns⟩ := state.2.segment
  have mid : segment.map Cell.point=answer := by
    have eq : (pre.map Cell.point++segment.map Cell.point)++post.map Cell.point=
        (pre.map Cell.point++answer)++post.map Cell.point := by simpa using values.trans sorted
    exact List.append_cancel_left (List.append_cancel_right eq)
  obtain ⟨n,copy,packet,ret,ext,rootN,fresh⟩ := returnMode_runs send k node pre post segment v physical owns root guard_ state.2.pivot state.2.predecessor
  have all_ := Routine.seq_runs 0 initial (Routine.seq_runs 0 (commit.sound 0 put).1 (Routine.seq_runs 0 flush copy))
  have len : segment.length=answer.length := by simpa using congrArg List.length mid
  have increase := early.trans mon
  refine ⟨n,b,all_.mono ?_ ?_,increase,?_,shr,same ▸ alive,?_,ret,extend_ _ _ _ ext state.1,state.2.detached.extend ext,rootN,SourceSplice.Extends.read ext state.2.count,?clock,?owned,?src⟩
  case owned =>
    rw [←same,←mid];exact ⟨k.heap,state.1,ext,fresh⟩
  · change ticks+1+(10+1+(work+1+(8*segment.length+18)))≤clock b-clock a-60
    change ticks+36*(newlyVisible a.store t.store).length+100≤clock t-clock a at fee
    change work+8*answer.length≤36*(newlyVisible a.store t.store).length+6+(clock b-clock t) at charge
    change clock a≤clock t at early
    omega
  · have us := initial.output_size
    have ks := flush.output_size
    have space := room k b state.1 state.2 ks
    have old : a.store=c.store∪sibling.store := forkAt_store ..
    rw [←old,←same] at space
    cases send
    · change max cap (max u.size (max cap k.size))≤max cap cap;omega
    · change max cap (max u.size (max cap (k.size+segment.length)))≤max cap (packetCap b);omega
  · rw [←same]
    exact .finish done_.step_ (trace.mapStep (fun _ _ _ _ h => h.1)) (.keep (by cases b.tree <;> simp [Form.Needs]))
  · rw [←same,←mid];exact packet

  case clock =>
    change 60≤clock b-clock a
    change clock a≤clock t at early
    change ticks+36*(newlyVisible a.store t.store).length+100≤clock t-clock a at fee
    omega
  case src =>
    rw [←same];exact ⟨t,visits,deaths,generated,⟨h,valid⟩,done_.step_,trace⟩

theorem checked_with_history {σ Q M E} {ops : Operations σ} {left right d live rep cap}
    (native : Replace M ops d rep cap) {m side c sibling time units cache loc v node childNode below dir pre post tag}
    (site : Site Q left right d live rep cap m side c sibling time units cache loc v node childNode below dir pre post tag)
    (forest : Storage→TraversalState σ→Prop)
    (reopen : ∀ b h, Replaced rep d side sibling dir node pre post v
      ⟨forkAt side c sibling cache loc,time,units⟩ b h → forest (setField (setField h node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ h k b,Extends h k → forest h b → forest k b)
    (cert : PhysicalStep σ)
    (again : TombstoneFlush.Raw E (fun a p b L => PathRun ops left right a p b L ∧ cert a p b L) (fun h b => forest h b ∧ Active d node pre post v h b)
      d live clock cap node (pre.map Cell.point) (post.map Cell.point) (ptr (headAddr post))) (l r : Form)
    (packetCap : TraversalState σ → ℕ)
    (room : ∀ (k : Mem) b, forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤packetCap b) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ n b, (checked Q M E).Runs m n (clock b-clock a) (max cap (packetCap b)) ∧
      clock a≤clock b ∧ CheckedRun ops live (.branch false l r) left right a v.point b (newlyVisible a.store b.store) ∧
      Removal live a.store b.store v.point ∧ (∀ p∈newlyVisible a.store b.store,live p=true) ∧
      Packet d n.heap (newlyVisible a.store b.store) (n.reg 0) ∧ n.reg 2=.ptr v.addr ∧ forest n.heap b ∧ Detached d n.heap v.point v.addr ∧
      History forest (PathRun ops left right) cert live a b v.point (newlyVisible a.store b.store) := by
  obtain ⟨n,b,go,mon,step,del,alive,packet,ret,ok,detached,_,_,_,_,hist⟩ := checked_mode_history true native site
    forest reopen extend_ cert again l r packetCap room
  exact ⟨n,b,go.mono (Nat.sub_le ..) le_rfl,mon,step,del,alive,packet rfl,ret,ok,detached,hist⟩

theorem checked_with_space {σ Q M E} {ops : Operations σ} {left right d live rep cap}
    (native : Replace M ops d rep cap) {m side c sibling time units cache loc v node childNode below dir pre post tag}
    (site : Site Q left right d live rep cap m side c sibling time units cache loc v node childNode below dir pre post tag)
    (forest : Storage→TraversalState σ→Prop)
    (reopen : ∀ b h, Replaced rep d side sibling dir node pre post v
      ⟨forkAt side c sibling cache loc,time,units⟩ b h → forest (setField (setField h node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ h k b,Extends h k → forest h b → forest k b)
    (again : TombstoneFlush.Raw E (PathRun ops left right) (fun h b => forest h b ∧ Active d node pre post v h b)
      d live clock cap node (pre.map Cell.point) (post.map Cell.point) (ptr (headAddr post))) (l r : Form)
    (packetCap : TraversalState σ → ℕ)
    (room : ∀ (k : Mem) b, forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤packetCap b) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ n b, (checked Q M E).Runs m n (clock b-clock a) (max cap (packetCap b)) ∧
      clock a≤clock b ∧ CheckedRun ops live (.branch false l r) left right a v.point b (newlyVisible a.store b.store) ∧
      Removal live a.store b.store v.point ∧ (∀ p∈newlyVisible a.store b.store,live p=true) ∧
      Packet d n.heap (newlyVisible a.store b.store) (n.reg 0) ∧ n.reg 2=.ptr v.addr ∧ forest n.heap b ∧ Detached d n.heap v.point v.addr := by
  obtain ⟨n,b,go,mon,checked_,del,alive,packet,ret,represented,pivot,_⟩ := checked_with_history native site forest reopen extend_
    (fun _ _ _ _ => True) (again.withCertificate fun _ _ _ _ _ _ _ _ _ => trivial) l r packetCap room
  exact ⟨n,b,go,mon,checked_,del,alive,packet,ret,represented,pivot⟩

/-- Without a resident free-space estimate the return packet takes exactly
one additional row per reported point. -/
theorem checked_runs {σ Q M E} {ops : Operations σ} {left right d live rep cap}
    (native : Replace M ops d rep cap) {m side c sibling time units cache loc v node childNode below dir pre post tag}
    (site : Site Q left right d live rep cap m side c sibling time units cache loc v node childNode below dir pre post tag)
    (forest : Storage→TraversalState σ→Prop)
    (reopen : ∀ b h, Replaced rep d side sibling dir node pre post v
      ⟨forkAt side c sibling cache loc,time,units⟩ b h → forest (setField (setField h node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ h k b,Extends h k → forest h b → forest k b)
    (again : TombstoneFlush.Raw E (PathRun ops left right) (fun h b => forest h b ∧ Active d node pre post v h b)
      d live clock cap node (pre.map Cell.point) (post.map Cell.point) (ptr (headAddr post))) (l r : Form) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ n b, (checked Q M E).Runs m n (clock b-clock a) (cap+(newlyVisible a.store b.store).length) ∧
      clock a≤clock b ∧ CheckedRun ops live (.branch false l r) left right a v.point b (newlyVisible a.store b.store) ∧
      Removal live a.store b.store v.point ∧ (∀ p∈newlyVisible a.store b.store,live p=true) ∧
      Packet d n.heap (newlyVisible a.store b.store) (n.reg 0) ∧ n.reg 2=.ptr v.addr ∧ forest n.heap b ∧ Detached d n.heap v.point v.addr := by
  dsimp only
  let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
  have old : a.store=c.store∪sibling.store := forkAt_store ..
  obtain ⟨n,b,go,rest⟩ := checked_with_space native site forest reopen extend_ again l r
    (fun b => cap+(newlyVisible a.store b.store).length)
    (fun k b _ _ size => old ▸ Nat.add_le_add_right size (newlyVisible a.store b.store).length)
  exact ⟨n,b,go.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),rest⟩

end DCH.JoinDelete.Physical.ForkPath
