module

public import DCH.JoinDelete.ForkDescent
import Mathlib.Tactic

/-! The public deletion entry receives only a stable point handle. It marks
the point, tests its prior root-visibility flag, and follows the top level
occurrence to the owning root. The returned live interval installs the new
visibility flags and its departed pivot is released. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.RootDelete
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open ExtractorMove (Mem Code)
open scoped Classical

def mark : Code := ops [.read 0 4 3,.write 0 3 0,.assignment (.clear 4),.write 0 4 4]
def hidden : Code := assign (.clear 0)
def enter : Code := ops [.read 0 5 2,.read 2 2 1]
def savePacket : Code := ops [.assignment (.copy 0 15),.assignment (.clear 1)]
def return_ : Code := assign (.copy 15 0)
def reveal : Routine 16 9 := .seq 0 (forget 2) (.seq 0 (savePacket.code 0)
  (.seq 0 (JoinVisibility.exposePacket.bank 6) (return_.code 0)))
def visible (Q : Routine 16 9) : Routine 16 9 := .seq 0 (enter.code 0) (.seq 0 Q reveal)
def erase (Q : Routine 16 9) : Routine 16 9 := .seq 0 (mark.code 0)
  (.branch (.equal 3 4) (hidden.code 0) (visible Q))

def marked (h : Storage) (base : ℕ) := setField (setField h base 3 (.ptr base)) base 4 .nil

/-- Flag installation changes precisely the fourth field of the returned
points' stable base records. The old level pivot leaves the heap. -/
structure Revealed (d : Directory) (h k : Storage) (p : Point) (slot : ℕ) (L : List Point) : Prop where
  keys : k.keys=h.keys.erase slot
  fields : ∀ i,k.lookup i=if i∈L.map d.base then
    ((unwound h (d.base p) slot).lookup i).map (fun r => Function.update r 4 (.ptr i)) else
      (unwound h (d.base p) slot).lookup i

theorem reveal_runs (m : Mem) (d : Directory) (p : Point) (slot : ℕ) (L : List Point)
    (old : Detached d m.heap p slot) (gone : p∉L) (cursor : m.reg 2=.ptr slot)
    (report : Packet d m.heap L (m.reg 0)) :
    ∃ n,reveal.Runs m n (5*L.length+21) m.size ∧ Packet d n.heap L (n.reg 0) ∧ Revealed d m.heap n.heap p slot L := by
  let u := forgotten m (d.base p) slot
  obtain ⟨pop,size⟩ := forget_runs 2 m d p slot cursor old
  obtain ⟨xs,first,chain,points,bases⟩ := report.contents
  obtain ⟨_,lk,_,_⟩ := old.payload.2
  have ch : Chain u.heap 1 xs := unwound_chain _ old chain
    (fun q hq eq => gone (eq ▸ points ▸ List.mem_map_of_mem hq)) (Finmap.mem_of_lookup_eq_some lk)
  let w := (u.put 15 (m.reg 0)).put 1 .nil
  have save : savePacket.exec u=some w := rfl
  obtain ⟨k,flags,keys,final,fields⟩ := JoinVisibility.exposePacket_runs (Store.base (K:=6) w) xs first
    (by simp [w,Store.base,Store.put]) ch
  let z := k.extend (Store.extra (R:=10) (K:=6) w)
  have out := JoinVisibility.exposePacket.bank_runs (Store.extra (R:=10) (K:=6) w) flags
  rw [Store.extend_base] at out
  let n := z.put 0 (m.reg 0)
  have ret : return_.exec z=some n := rfl
  have run := Routine.seq_runs 0 pop (Routine.seq_runs 0 (savePacket.sound 0 save).1
    (Routine.seq_runs 0 out (return_.sound 0 ret).1))
  have len : xs.length=L.length := by simpa using congrArg List.length points
  have bases' : xs.map Cell.base=L.map d.base := by rw [←points,List.map_map];exact List.map_congr_left bases
  refine ⟨n,run.mono ?_ ?_,⟨xs,by simpa [n,Store.put] using first,final,points,bases⟩,⟨?_,?_⟩⟩
  · change 11+1+(4+1+(5*xs.length+1+1+1))≤_;omega
  · change max m.size (max u.size (max u.size k.size))≤m.size
    have same : k.size=u.size := congrArg Finset.card keys
    change u.size+1=m.size at size
    omega
  · change k.heap.keys=m.heap.keys.erase slot
    rw [keys];simp [w,u,forgotten,popped,unwound,Store.base,Store.put,set_keys,Finmap.keys_erase]
  · intro i
    rw [show n.heap=k.heap from rfl,←show (Store.base (K:=6) w).heap=unwound m.heap (d.base p) slot from rfl,←bases'];exact fields i

/-- A physical checked root for the marked live predicate. The preserved
pivot carries the base and is detached from its old downward path. -/
def RootFrame (Q : Routine 16 9) (ops : Operations σ) (f : Form) (live : Point→Bool) (d : Directory)
    (a : TraversalState σ) (p : Point) (h : Storage) (node slot cap : ℕ)
    (extra : Storage→TraversalState σ→List Point→Prop) :=
  ∀ m : Mem, m.heap=h → m.size≤cap → m.reg 0=.ptr (d.base p) → m.reg 1=.ptr node → m.reg 2=.ptr slot →
    ∃ n b,Q.Runs m n (clock b-clock a) cap ∧ CheckedRun.atForm ops (markBit live p) f a p b (newlyVisible a.store b.store) ∧
      Removal (markBit live p) a.store b.store p ∧ (∀ q∈newlyVisible a.store b.store,markBit live p q=true) ∧
      Packet d n.heap (newlyVisible a.store b.store) (n.reg 0) ∧ n.reg 2=.ptr slot ∧ Detached d n.heap p slot ∧
      extra n.heap b (newlyVisible a.store b.store)

def RootCall (Q : Routine 16 9) (ops : Operations σ) (f : Form) (live : Point→Bool) (d : Directory)
    (a : TraversalState σ) (p : Point) (h : Storage) (node slot cap : ℕ)
    (extra : TraversalState σ→List Point→Prop := fun _ _ => True) :=
  RootFrame Q ops f live d a p h node slot cap (fun _ => extra)

structure PublicResult (ops : Operations σ) (f : Form) (live : Point→Bool) (d : Directory)
    (a b : TraversalState σ) (p : Point) (hit : Bool) (L : List Point) (n : Mem) : Prop where
  trace : DeleteRun ops f live a p b hit L
  state : livePoints b (markBit live p)=(livePoints a live).erase p
  root : RootLive b (markBit live p)
  visible : hit=true ↔ p∈UpperChain (livePoints a live)
  report : L=newlyVisible (livePoints a live) ((livePoints a live).erase p)
  packet : Packet d n.heap L (n.reg 0)

private theorem marked_iff (live : Point→Bool) (p q : Point) : markBit live p q=true ↔ q≠p ∧ live q=true := by
  by_cases eq : q=p <;> simp [markBit,eq]

private theorem visible_meaning {ops : Operations σ} {d f live a b p n}
    (old : RootLive a live) (hit : p∈UpperChain a.store)
    (step : CheckedRun.atForm ops (markBit live p) f a p b (newlyVisible a.store b.store))
    (del : Removal (markBit live p) a.store b.store p) (alive : ∀ q∈newlyVisible a.store b.store,markBit live p q=true)
    (packet : Packet d n.heap (newlyVisible a.store b.store) (n.reg 0)) :
    PublicResult ops f live d a b p true (newlyVisible a.store b.store) n := by
  have same : livePoints b (markBit live p)=(livePoints a live).erase p := by
    ext q
    simp only [livePoints,Finset.mem_filter,Finset.mem_erase,marked_iff]
    exact ⟨fun ⟨hq,ne,on_⟩ => ⟨ne,del.subset hq,on_⟩,fun ⟨ne,hq,on_⟩ =>
      ⟨del.preserve q hq ne (.inl ((marked_iff live p q).mpr ⟨ne,on_⟩)),ne,on_⟩⟩
  have ok : RootLive b (markBit live p) := by
    intro q hq
    by_cases seen : q∈UpperChain a.store
    · exact (marked_iff live p q).mpr ⟨fun eq => del.absent (eq ▸ upperVertices_subset _ (mem_vertexFinset.mp hq)),
        old q (mem_vertexFinset.mpr (mem_upperChain.mp seen))⟩
    · exact alive q (List.mem_filter.mpr ⟨mem_upperChain.mpr (mem_vertexFinset.mp hq),by simpa using seen⟩)
  have prev := root_chain a live old
  have now := (root_chain b (markBit live p) ok).trans (congrArg UpperChain same)
  exact ⟨.visible step,same,ok,by simp [←prev,hit],by simp [newlyVisible,prev,now],packet⟩

theorem erase_with_frame {Q : Routine 16 9} {ops : Operations σ} {d f live} (m : Mem) (a : TraversalState σ) (p : Point)
    (cap : ℕ) (root : RootLive a live) (size : m.size≤cap) (base : m.reg 0=.ptr (d.base p))
    (flag_ : FingerTree.Code.read m.heap (d.base p) 4=some (flag (d.base p) (decide (p∈UpperChain a.store))))
    (extra : Storage→TraversalState σ→List Point→Prop)
    (entry : p∈UpperChain a.store → ∃ node slot,
      FingerTree.Code.read (marked m.heap (d.base p)) (d.base p) 5=some (.ptr slot) ∧
      FingerTree.Code.read (marked m.heap (d.base p)) slot 2=some (.ptr node) ∧
      RootFrame Q ops f live d a p (marked m.heap (d.base p)) node slot cap extra) :
    ∃ n b hit L,(erase Q).Runs m n (clock b-clock a+5*L.length+38) cap ∧ PublicResult ops f live d a b p hit L n ∧
      (if hit then ∃ h slot,FingerTree.Code.read (marked m.heap (d.base p)) (d.base p) 5=some (.ptr slot) ∧
        extra h b L ∧ Revealed d h n.heap p slot L else b=a ∧ L=[] ∧ n.heap=marked m.heap (d.base p)) := by
  let seen := flag (d.base p) (decide (p∈UpperChain a.store))
  obtain ⟨row,lk,word⟩ := fetch flag_
  let w : Mem := ⟨((m.put 3 seen).put 4 .nil).reg,marked m.heap (d.base p)⟩
  have start : mark.exec m=some w := by
    simp [mark,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,base,lk,word,w,seen,marked,setField,Store.put,Function.update]
  have sizeW : w.size=m.size := by simp [w,Store.size,marked,set_keys]
  by_cases hit : p∈UpperChain a.store
  · obtain ⟨node,slot,top,own,checked⟩ := entry hit
    obtain ⟨r,baseL,t⟩ := fetch top
    obtain ⟨s,slotL,o⟩ := fetch own
    let u := (w.put 2 (.ptr slot)).put 1 (.ptr node)
    have args : enter.exec w=some u := by
      simp [enter,BridgeCode.ops,Script.exec,Atom.exec,show w.reg 0=.ptr (d.base p) from base,
        show w.heap.lookup (d.base p)=some r from baseL,t,show w.heap.lookup slot=some s from slotL,o,u,Store.put,Function.update]
    obtain ⟨k,b,go,step,del,alive,packet,ret,detached,more⟩ := checked u rfl (sizeW ▸ size) base
      (by simp [u,Store.put]) (by simp [u,Store.put,Function.update])
    let L := newlyVisible a.store b.store
    have gone : p∉L := fun hp => (of_decide_eq_true (List.mem_filter.mp hp).2) hit
    obtain ⟨n,expose,out,released⟩ := reveal_runs k d p slot L detached gone ret packet
    have vr := Routine.seq_runs 0 (enter.sound 0 args).1 (Routine.seq_runs 0 go expose)
    have test : (Comparison.equal 3 4).target w=some false := by simp [w,seen,flag,hit,Store.put,Function.update,Comparison.target]
    have bran := Routine.branch_runs (P:=hidden.code 0) (Q:=visible Q) test vr
    refine ⟨n,b,true,L,(Routine.seq_runs 0 (mark.sound 0 start).1 bran).mono ?_ ?_,
      visible_meaning root hit step del alive out,k.heap,slot,top,more,released⟩
    · change 8+1+(4+1+(clock b-clock a+1+(5*L.length+21))+1)≤_;omega
    · have := go.output_size;omega
  · let n := w.put 0 .nil
    have skip : hidden.exec w=some n := rfl
    have test : (Comparison.equal 3 4).target w=some true := by simp [w,seen,flag,hit,Store.put,Function.update,Comparison.target]
    have old := root_chain a live root
    have newRoot : RootLive a (markBit live p) := fun q hq => (marked_iff live p q).mpr
      ⟨fun eq => hit (eq ▸ mem_upperChain.mpr (mem_vertexFinset.mp hq)),root q hq⟩
    have same : livePoints a (markBit live p)=(livePoints a live).erase p := by
      ext q;simp only [livePoints,Finset.mem_filter,Finset.mem_erase,marked_iff];tauto
    have after_ := (root_chain a (markBit live p) newRoot).trans (congrArg UpperChain same)
    have bran := Routine.branch_runs (P:=hidden.code 0) (Q:=visible Q) test (hidden.sound 0 skip).1
    refine ⟨n,a,false,[],(Routine.seq_runs 0 (mark.sound 0 start).1 bran).mono ?_ ?_,
      ⟨.hidden hit,same,newRoot,by simp [←old,hit],?_,⟨[],by simp [n,Store.put,head],trivial,rfl,by simp⟩⟩,⟨rfl,rfl,rfl⟩⟩
    · simp [mark,hidden,BridgeCode.ops,assign,Script.cost]
    · simp [sizeW,size]
    · simp [newlyVisible,←old,←after_]

theorem erase_with_post {Q : Routine 16 9} {ops : Operations σ} {d f live} (m : Mem) (a : TraversalState σ) (p : Point)
    (cap : ℕ) (root : RootLive a live) (size : m.size≤cap) (base : m.reg 0=.ptr (d.base p))
    (flag_ : FingerTree.Code.read m.heap (d.base p) 4=some (flag (d.base p) (decide (p∈UpperChain a.store))))
    (extra : TraversalState σ→List Point→Prop)
    (entry : p∈UpperChain a.store → ∃ node slot,
      FingerTree.Code.read (marked m.heap (d.base p)) (d.base p) 5=some (.ptr slot) ∧
      FingerTree.Code.read (marked m.heap (d.base p)) slot 2=some (.ptr node) ∧
      RootCall Q ops f live d a p (marked m.heap (d.base p)) node slot cap extra) :
    ∃ n b hit L,(erase Q).Runs m n (clock b-clock a+5*L.length+38) cap ∧ PublicResult ops f live d a b p hit L n ∧
      (if hit then extra b L else b=a ∧ L=[]) := by
  obtain ⟨n,b,hit,L,go,geometry,physical⟩ := erase_with_frame m a p cap root size base flag_ (fun _ => extra) entry
  refine ⟨n,b,hit,L,go,geometry,?_⟩
  cases hit with
  | false => exact ⟨physical.1,physical.2.1⟩
  | true => obtain ⟨_,_,_,result,_⟩ := physical;exact result

theorem erase_runs {Q : Routine 16 9} {ops : Operations σ} {d f live} (m : Mem) (a : TraversalState σ) (p : Point)
    (cap : ℕ) (root : RootLive a live) (size : m.size≤cap) (base : m.reg 0=.ptr (d.base p))
    (flag_ : FingerTree.Code.read m.heap (d.base p) 4=some (flag (d.base p) (decide (p∈UpperChain a.store))))
    (entry : p∈UpperChain a.store → ∃ node slot,
      FingerTree.Code.read (marked m.heap (d.base p)) (d.base p) 5=some (.ptr slot) ∧
      FingerTree.Code.read (marked m.heap (d.base p)) slot 2=some (.ptr node) ∧
      RootCall Q ops f live d a p (marked m.heap (d.base p)) node slot cap) :
    ∃ n b hit L,(erase Q).Runs m n (clock b-clock a+5*L.length+38) cap ∧ PublicResult ops f live d a b p hit L n := by
  obtain ⟨n,b,hit,L,go,result,_⟩ := erase_with_post m a p cap root size base flag_ (fun _ _ => True) entry
  exact ⟨n,b,hit,L,go,result⟩

end DCH.JoinDelete.Physical.RootDelete
