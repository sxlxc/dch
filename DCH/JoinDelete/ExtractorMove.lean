module

public import DCH.JoinDelete.PhysicalExtractor
public import DCH.Machine.RegisterBank
public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Run the move batch of CheckExtractor on the parent's physical hull.
The cursor reads each shell's stable base and its owning leaf. A base
outside the extractor is passed to the left child's visible-deletion
program. The controller retains its traversal registers across that call. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorMove
open PointerMachine Merger.Physical Merger.Physical.BridgeCode FingerTree.Code Finset
open scoped Classical

abbrev Local := Store 10 9
abbrev Mem := Store 16 9
abbrev Code := Script 16 9

/-- The parent's shells remain caller-owned while the left subtree changes.
The owner of a point in the child may change to a different child leaf. -/
structure View (h : Storage) (outer : List Cell) (X : Finset Point) (owner : ℕ) : Prop where
  chain : Chain h 1 outer
  owns : ∀ c ∈ outer, ∃ row, h.lookup c.base=some row ∧ (row 2=.ptr owner ↔ c.point∈X)

theorem View.ofDirectory {d : Directory} {h C X live outer owner}
    (rep : d.Rep h (C ∪ X) live) (hull : JoinVisibility.HullList d h (C ∪ X) outer)
    (owners : ∀ p ∈ C ∪ X, d.leaf p=owner ↔ p∈X) : View h outer X owner := by
  refine ⟨hull.chain,fun c hc => ?_⟩
  have mem : c.point ∈ C ∪ X := upperVertices_subset _ (mem_upperChain.mp (hull.points ▸ List.mem_map_of_mem hc))
  refine ⟨_,hull.handles c hc ▸ rep c.point mem,?_⟩
  exact (Word.ptr.injEq ..).to_iff.trans (owners c.point mem)

def moved (X : Finset Point) (xs : List Cell) : List Point :=
  (xs.map Cell.point).filter fun p => decide (p ∉ X)

/-- The lower ten registers implement the child call. They receive the
base in register zero and the child's root header in register one. -/
def Child (Q : Routine 10 9) (step : PhysicalStep σ) (rep : Storage → TraversalState σ → Prop)
    (live : Point → Bool) (spent : TraversalState σ → ℕ) (cap node owner : ℕ) (X : Finset Point)
    (outer : List Cell) := ∀ (s : Local) (a : TraversalState σ) (c : Cell), c∈outer →
  rep s.heap a → View s.heap outer X owner → s.size≤cap → c.point∈vertexFinset a.store →
  s.reg 0=.ptr c.base → s.reg 1=.ptr node →
  ∃ (n : Local) (b : TraversalState σ) (L : List Point), Q.Runs s n (spent b-spent a) cap ∧
    spent a ≤ spent b ∧ rep n.heap b ∧ View n.heap outer X owner ∧
    step a c.point b L ∧ Removal live a.store b.store c.point

/-- All continuation words for an extractor traversal can be recovered
from its persistent parent slot after a full-register child returns. -/
structure Saved (s : Mem) (c : Cell) (node owner : ℕ) (root : Word) : Prop where
  cursor : s.reg 10=.ptr c.addr
  owner_ : s.reg 11=.ptr owner
  child : s.reg 12=.ptr node
  zero : s.reg 13=.nil
  more : s.reg 14=.ptr owner
  entry : s.reg 15=root

def FullChild (Q : Routine 16 9) (step : PhysicalStep σ) (rep : Storage → TraversalState σ → Prop)
    (live : Point→Bool) (spent : TraversalState σ→ℕ) (extra cap node owner : ℕ) (X : Finset Point) (outer : List Cell) :=
  ∀ (s : Mem) (a : TraversalState σ) (c : Cell), c∈outer → rep s.heap a → View s.heap outer X owner →
  s.size≤cap → c.point∈vertexFinset a.store → s.reg 0=.ptr c.base → s.reg 1=.ptr node → Saved s c node owner (head outer) →
  ∃ (n : Mem) (b : TraversalState σ) (L : List Point),Q.Runs s n (extra+(spent b-spent a)) cap ∧ spent a≤spent b ∧ rep n.heap b ∧ View n.heap outer X owner ∧
    step a c.point b L ∧ Removal live a.store b.store c.point ∧ Saved n c node owner (head outer)

theorem Child.full {Q step rep live spent cap node owner X outer} (child : Child (σ:=σ) Q step rep live spent cap node owner X outer) :
    FullChild (Q.bank 6) step rep live spent 0 cap node owner X outer := by
  intro s a c hc ok view size hit base node_ saved
  obtain ⟨k,b,L,go,mon,state,view',path,del⟩ := child (Store.base (K:=6) s) a c hc ok view size hit base node_
  have out := Q.bank_runs (Store.extra (R:=10) (K:=6) s) go
  rw [Store.extend_base] at out
  exact ⟨k.extend (Store.extra (R:=10) (K:=6) s),b,L,by simpa using out,mon,state,view',path,del,⟨saved.cursor,saved.owner_,saved.child,saved.zero,saved.more,saved.entry⟩⟩

def guard : Code := .branch (.equal 10 13) (assign (.copy 13 14)) (assign (.copy 11 14))
def initial : Code := .seq (ops [.assignment (.copy 10 15),.assignment (.clear 13)]) guard
def inspect : Code := ops [.read 10 0 0,.read 0 2 1]
def dispatchFull (Q : Routine 16 9) : Routine 16 9 := .branch (.equal 1 11) (.skip ..)
  (.seq 0 ((assign (.copy 12 1) : Code).code 0) Q)
def advance : Code := .seq (load 10 1 10) guard
def bodyFull (Q : Routine 16 9) : Routine 16 9 :=
  .seq 0 (inspect.code 0) (.seq 0 (dispatchFull Q) (advance.code 0))
def walkFull (Q : Routine 16 9) : Routine 16 9 := .repeatWhile (.equal 14 11) 0 (bodyFull Q)
def programFull (Q : Routine 16 9) : Routine 16 9 := .seq 0 (initial.code 0) (walkFull Q)

def dispatch (Q : Routine 10 9) := dispatchFull (Q.bank 6)
def body (Q : Routine 10 9) := bodyFull (Q.bank 6)
def walk (Q : Routine 10 9) := walkFull (Q.bank 6)
def program (Q : Routine 10 9) := programFull (Q.bank 6)

private def Cursor (s : Mem) (xs : List Cell) (owner node : ℕ) (root : Word) :=
  s.reg 10=head xs ∧ s.reg 11=.ptr owner ∧ s.reg 12=.ptr node ∧ s.reg 13=.nil ∧
  s.reg 14=(if xs.isEmpty then .nil else .ptr owner) ∧ s.reg 15=root

private theorem guard_exec (s : Mem) (xs : List Cell) (owner : ℕ)
    (cur : s.reg 10=head xs) (own : s.reg 11=.ptr owner) (null : s.reg 13=.nil) :
    guard.exec s=some (s.put 14 (if xs.isEmpty then .nil else .ptr owner)) := by
  cases xs <;> simp [guard,Script.exec,Comparison.target,cur,null,own,head,assign,Atom.exec,Assignment.eval]

private structure Batch {σ} (Q : Routine 16 9) (step : PhysicalStep σ)
    (rep : Storage → TraversalState σ → Prop) (spent : TraversalState σ → ℕ)
    (extra cap owner node : ℕ) (X : Finset Point) (outer xs : List Cell) (root : Word)
    (m n : Mem) (a b : TraversalState σ) : Prop where
  run : (walkFull Q).Runs m n ((20+extra)*xs.length+1+(spent b-spent a)) cap
  clock : spent a≤spent b
  size : n.size≤cap
  state : rep n.heap b
  view : View n.heap outer X owner
  cursor : Cursor n [] owner node root
  moves : MoveRun step a (moved X xs) b
  shrink : b.store ⊆ a.store
  excludes : Disjoint b.store (moved X xs).toFinset

private theorem walk_runs {Q : Routine 16 9} {step : PhysicalStep σ} {rep live spent extra cap node owner X outer}
    (child : FullChild Q step rep live spent extra cap node owner X outer) (xs : List Cell)
    (incl : ∀ c ∈ xs, c ∈ outer) (nd : (xs.map Cell.point).Nodup) (m : Mem) (a : TraversalState σ)
    (state : rep m.heap a) (view : View m.heap outer X owner) (size : m.size≤cap) (root : Word) (atHead : root=head outer)
    (port : Cursor m xs owner node root) (chain : Chain m.heap 1 xs)
    (vis : ∀ c∈xs, c.point∉X → c.point∈vertexFinset a.store)
    (suffix_ : ∀ h, Chain h 1 outer → Chain h 1 xs) :
    ∃ n b, Batch Q step rep spent extra cap owner node X outer xs root m n a b := by
  induction xs generalizing m a with
  | nil =>
    have done_ : (Comparison.equal 14 11).target m=some false := by
      simp [Comparison.target,port.2.2.2.2.1,port.2.1]
    exact ⟨m,a,(Routine.while_done (reg:=0) (body:=bodyFull Q) done_).mono (by simp) size,
      le_rfl,size,state,view,port,.nil,Subset.rfl,by simp [moved]⟩
  | cons c xs ih =>
    let more := fun d (hd : d∈xs) => incl d (List.mem_cons_of_mem c hd)
    let tail := fun h (ch : Chain h 1 outer) => (suffix_ h ch).tail
    have go : (Comparison.equal 14 11).target m=some true := by
      simp [Comparison.target,port.2.2.2.2.1,port.2.1]
    obtain ⟨row,lk,base,_,_,_⟩ := chain
    obtain ⟨br,bl,mem⟩ := view.owns c (incl c List.mem_cons_self)
    let u := (m.put 0 (.ptr c.base)).put 1 (br 2)
    have peek : inspect.exec m=some u := by
      simp [inspect,ops,Script.exec,Atom.exec,port.1,head,lk,base,bl,u,Store.put,Function.update]
    have uPort : Cursor u (c::xs) owner node root := port
    have u1 : u.reg 1=br 2 := by simp [u,Store.put]
    have seen := inspect.sound 0 peek
    have iterate {v : Mem} {b : TraversalState σ} (budget : ℕ) (call : (dispatchFull Q).Runs u v budget cap)
        (before : spent a≤spent b) (charge : budget≤4+extra+(spent b-spent a)) (sv : v.size≤cap)
        (rv : rep v.heap b) (vv : View v.heap outer X owner) (cv : Cursor v (c::xs) owner node root)
        (available : ∀ e∈xs,e.point∉X → e.point∈vertexFinset b.store) :
        ∃ z t, Batch Q step rep spent extra cap owner node X outer xs root
          ((v.put 10 (head xs)).put 14 (if xs.isEmpty then .nil else .ptr owner)) z b t ∧
          (walkFull Q).Runs m z ((20+extra)*(c::xs).length+1+(spent t-spent a)) cap := by
      let w := (v.put 10 (head xs)).put 14 (if xs.isEmpty then .nil else .ptr owner)
      obtain ⟨cur,own,ch,null,_,held⟩ := cv
      obtain ⟨r,read_,_,nxt,_,_⟩ := suffix_ v.heap vv.chain
      have move : advance.exec v=some w := by
        have g := guard_exec (v.put 10 (head xs)) xs owner (by simp [Store.put]) own null
        simp [advance,load,Script.exec,Atom.exec,cur,head,read_,nxt,w] at g ⊢
        exact g
      have nw : Cursor w xs owner node root := ⟨by simp [w,Store.put,Function.update],own,ch,null,
        by simp [w,Store.put],held⟩
      obtain ⟨z,t,bst⟩ := ih more (List.nodup_cons.mp nd).2 w b rv vv sv nw (tail _ vv.chain) available tail
      have first := Routine.seq_runs 0 seen.1 (Routine.seq_runs 0 call (advance.sound 0 move).1)
      have loop := Routine.while_step go first bst.run
      refine ⟨z,t,bst,loop.mono ?_ ?_⟩
      · have clock := bst.clock
        change 4+1+(budget+1+4)+2+((20+extra)*xs.length+1+(spent t-spent b)) ≤ _
        simp only [List.length_cons,Nat.mul_succ]; omega
      · change max (max m.size (max m.size (max cap v.size))) (max v.size cap) ≤ cap
        simp [size,sv]
    by_cases old : c.point∈X
    · have eq : (Comparison.equal 1 11).target u=some true := by simp [Comparison.target,u1,uPort.2.1,mem.mpr old]
      have skip : (dispatchFull Q).Runs u u 1 cap := (Routine.branch_runs (P:=Routine.skip 16 9)
        (Q:=.seq 0 ((assign (.copy 12 1) : Code).code 0) Q) eq (Routine.skip_runs u)).mono (by decide) (by simp only [max_self]; exact size)
      obtain ⟨z,t,bs,run⟩ := iterate 1 skip le_rfl (by omega) size state view uPort
        (fun e he hx => vis e (.tail _ he) hx)
      exact ⟨z,t,run,bs.clock,bs.size,bs.state,bs.view,bs.cursor,by simpa [moved,old] using bs.moves,
        bs.shrink,by simpa [moved,old] using bs.excludes⟩
    · have eq : (Comparison.equal 1 11).target u=some false := by
        simp [Comparison.target,u1,uPort.2.1,show br 2 ≠ .ptr owner from fun h => old (mem.mp h)]
      let w := u.put 1 (.ptr node)
      have load_ : (assign (.copy 12 1) : Code).exec u=some w := by simp [assign,Script.exec,Atom.exec,Assignment.eval,uPort.2.2.1,w]
      have saved : Saved w c node owner (head outer) :=
        ⟨uPort.1,uPort.2.1,uPort.2.2.1,uPort.2.2.2.1,uPort.2.2.2.2.1,uPort.2.2.2.2.2.trans atHead⟩
      obtain ⟨v,b,L,act,time,rn,vn,step_,shrink,restored⟩ := child w a c (incl c List.mem_cons_self) state view size
        (vis c List.mem_cons_self old) (by simp [w,u,Store.put,Function.update]) (by simp [w,Store.put]) saved
      have taken := Routine.branch_runs (P:=Routine.skip 16 9) eq (Routine.seq_runs 0 ((assign (.copy 12 1) : Code).sound 0 load_).1 act)
      have taken' : (dispatchFull Q).Runs u v (4+extra+(spent b-spent a)) cap := taken.mono (by simp [assign,Script.cost];omega)
        (by change max m.size (max m.size cap) ≤ cap; simp [size])
      have cv : Cursor v (c::xs) owner node root :=
        ⟨restored.cursor,restored.owner_,restored.child,restored.zero,restored.more,restored.entry.trans atHead.symm⟩
      obtain ⟨z,t,bs,run⟩ := iterate _ taken' time le_rfl act.output_size rn vn cv (by
        intro e he hx
        have hv := vis e (.tail _ he) hx
        have ne : e.point≠c.point := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ List.mem_map_of_mem he)
        exact visible_in_child shrink.subset (shrink.preserve _ (upperVertices_subset _ (mem_vertexFinset.mp hv)) ne (.inr hv)) hv)
      refine ⟨z,t,run,time.trans bs.clock,bs.size,bs.state,bs.view,bs.cursor,
        by simpa [moved,old] using MoveRun.cons step_ bs.moves,bs.shrink.trans shrink.subset,?_⟩
      rw [show moved X (c::xs)=c.point::moved X xs by simp [moved,old]]
      exact disjoint_left.mpr (fun p hp h => (List.mem_cons.mp (List.mem_toFinset.mp h)).elim
        (fun eq => shrink.absent (eq ▸ bs.shrink hp)) (fun hz => disjoint_left.mp bs.excludes hp (List.mem_toFinset.mpr hz)))

theorem extract_schedule {C X : Finset Point} {xs : List Cell}
    (points : xs.map Cell.point=UpperChain (C ∪ X)) (dis : Disjoint C X)
    (visible : X ⊆ vertexFinset (C ∪ X)) (need : needsExtraction C X) :
    let P := vertexFinset C ∩ vertexFinset (C ∪ X)
    moved X xs = extractList C X ∧ (moved X xs).toFinset=P ∧ xs.length≤2*P.card := by
  let V := vertexFinset (C ∪ X)
  let P := vertexFinset C ∩ V
  have split : X ∪ P=V := (extract_relocate C X dis visible).2.1
  have child : P ⊆ C := fun _ h => upperVertices_subset _ (mem_vertexFinset.mp (mem_inter.mp h).1)
  have apart : Disjoint X P := dis.symm.mono_right child
  have mapped : moved X xs=extractList C X := by simp [moved,points,extractList]
  have len : xs.length=V.card := by simpa [V,chain_length] using congrArg List.length points
  have held : P.card ≤ (vertexFinset C).card := card_le_card inter_subset_left
  have card := card_union_of_disjoint apart
  rw [split] at card
  change (vertexFinset C).card+3*X.card < 2*V.card at need
  refine ⟨mapped,?_,?_⟩
  · ext p
    have mem : p∈V ↔ p∈X ∨ p∈P := by rw [←split,mem_union]
    have sep : p∈X → p∉P := fun hx hp => disjoint_left.mp apart hx hp
    simp only [moved,points,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_upperChain]
    change (p∈upperVertices (↑(C∪X) : Set Point) ∧ p∉X) ↔ p∈P
    rw [←mem_vertexFinset]; change (p∈V ∧ p∉X) ↔ p∈P
    tauto
  · change xs.length≤2*P.card
    omega

/-- The interpreter charges the actual child instruction counter by
telescoping over exactly those points in the paper's ordered move list.
A failed density test pays for the whole scan in the number of moves. -/
theorem programFull_runs {Q : Routine 16 9} {step : PhysicalStep σ} {rep live spent extra cap node owner X outer}
    (child : FullChild Q step rep live spent extra cap node owner X outer)
    (m : Mem) (a : TraversalState σ) (state : rep m.heap a) (view : View m.heap outer X owner)
    (size : m.size≤cap) (points : outer.map Cell.point=UpperChain (a.store∪X))
    (old : Disjoint a.store X) (visible : X⊆vertexFinset (a.store∪X)) (need : needsExtraction a.store X)
    (cur : m.reg 10=head outer) (own : m.reg 11=.ptr owner) (atNode : m.reg 12=.ptr node) :
    let P := vertexFinset a.store ∩ vertexFinset (a.store∪X)
    ∃ (n : Mem) (b : TraversalState σ), (programFull Q).Runs m n ((40+2*extra)*P.card+9+(spent b-spent a)) cap ∧
      spent a≤spent b ∧ n.size≤cap ∧ rep n.heap b ∧ View n.heap outer X owner ∧
      n.reg 11=.ptr owner ∧ n.reg 12=.ptr node ∧ n.reg 13=.nil ∧ n.reg 15=head outer ∧ MoveRun step a (extractList a.store X) b ∧
      b.store⊆a.store ∧ Disjoint b.store P := by
  obtain ⟨seq_,members,len⟩ := extract_schedule points old visible need
  let u := (m.put 15 (head outer)).put 13 .nil
  let z := u.put 14 (if outer.isEmpty then .nil else .ptr owner)
  have null : u.reg 13=.nil := by simp [u,Store.put]
  have prep : initial.exec m=some z := by
    have test := guard_exec u outer owner cur own null
    simp [initial,ops,Script.exec,Atom.exec,Assignment.eval,cur,u,z] at test ⊢
    exact test
  have zp : Cursor z outer owner node (head outer) := ⟨cur,own,atNode,null,by simp [z,Store.put],
    by simp [z,u,Store.put,Function.update]⟩
  have nd : (outer.map Cell.point).Nodup := points ▸ (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  obtain ⟨n,b,batch⟩ := walk_runs child outer (fun _ h => h) nd z a state view size _ rfl zp view.chain
    (fun c hc hx => (mem_inter.mp (members ▸ (List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_map_of_mem (f:=Cell.point) hc,decide_eq_true hx⟩)) : c.point∈vertexFinset a.store∩vertexFinset (a.store∪X))).1)
    (fun _ h => h)
  refine ⟨n,b,(Routine.seq_runs 0 (initial.sound 0 prep).1 batch.run).mono ?_ ?_,batch.clock,batch.size,
    batch.state,batch.view,batch.cursor.2.1,batch.cursor.2.2.1,batch.cursor.2.2.2.1,batch.cursor.2.2.2.2.2,seq_ ▸ batch.moves,
    batch.shrink,members ▸ batch.excludes⟩
  · change 7+1+((20+extra)*outer.length+1+(spent b-spent a)) ≤ _
    have le := Nat.mul_le_mul_left (20+extra) len
    have eq : (20+extra)*(2*(vertexFinset a.store ∩ vertexFinset (a.store∪X)).card)=
        (40+2*extra)*(vertexFinset a.store ∩ vertexFinset (a.store∪X)).card := by ring
    omega
  · simpa using size

theorem program_runs {Q : Routine 10 9} {step : PhysicalStep σ} {rep live spent cap node owner X outer}
    (child : Child Q step rep live spent cap node owner X outer)
    (m : Mem) (a : TraversalState σ) (state : rep m.heap a) (view : View m.heap outer X owner)
    (size : m.size≤cap) (points : outer.map Cell.point=UpperChain (a.store∪X))
    (old : Disjoint a.store X) (visible : X⊆vertexFinset (a.store∪X)) (need : needsExtraction a.store X)
    (cur : m.reg 10=head outer) (own : m.reg 11=.ptr owner) (atNode : m.reg 12=.ptr node) :
    let P := vertexFinset a.store ∩ vertexFinset (a.store∪X)
    ∃ (n : Mem) (b : TraversalState σ), (program Q).Runs m n (40*P.card+9+(spent b-spent a)) cap ∧
      spent a≤spent b ∧ n.size≤cap ∧ rep n.heap b ∧ View n.heap outer X owner ∧
      n.reg 11=.ptr owner ∧ n.reg 12=.ptr node ∧ n.reg 13=.nil ∧ n.reg 15=head outer ∧ MoveRun step a (extractList a.store X) b ∧
      b.store⊆a.store ∧ Disjoint b.store P := by
  simpa [program] using programFull_runs child.full m a state view size points old visible need cur own atNode

/-- Keep the old outer list as the new extractor. Reassign its points' stable
owner pointers after the child has finished using them for its deletions. -/
def adoptStep : Code := .seq (ops [.read 10 0 0,.write 0 2 11]) advance
def adoptLoop : Routine 16 9 := .repeatWhile (.equal 14 11) 0 (adoptStep.code 0)
def rewind : Code := .seq (assign (.copy 15 10)) guard
def adopt : Routine 16 9 := .seq 0 (rewind.code 0) adoptLoop

private theorem adopt_loop_runs (xs : List Cell) (m : Mem) (owner node : ℕ) (root : Word)
    (port : Cursor m xs owner node root) (chain : Chain m.heap 1 xs) :
    ∃ n, adoptLoop.Runs m n (11*xs.length+1) m.size ∧ Cursor n [] owner node root ∧
      Preserves m.heap n.heap 2 ∧ ∀ i, FingerTree.Code.read n.heap i 2 =
        if i ∈ xs.map Cell.base then some (.ptr owner) else FingerTree.Code.read m.heap i 2 := by
  induction xs generalizing m with
  | nil =>
    have stop : (Comparison.equal 14 11).target m=some false := by simp [Comparison.target,port.2.2.2.2.1,port.2.1]
    exact ⟨m,(Routine.while_done (reg:=0) (body:=adoptStep.code 0) stop).mono (by simp) le_rfl,port,.refl ..,by simp⟩
  | cons c xs ih =>
    obtain ⟨cur,own,ch,null,tag,held⟩ := port
    have go : (Comparison.equal 14 11).target m=some true := by simp [Comparison.target,tag,own]
    obtain ⟨row,lk,base,next,⟨br,bk,_,_⟩,tail⟩ := chain
    let h := SourceSplice.setField m.heap c.base 2 (.ptr owner)
    have hp : Preserves m.heap h 2 := by rw [show h=m.heap.insert c.base (Function.update br 2 (.ptr owner)) by simp [h,SourceSplice.setField,bk]]; exact .edit bk ..
    let u : Mem := ⟨(m.put 0 (.ptr c.base)).reg,h⟩
    let z := u.put 10 (head xs)
    let w := z.put 14 (if xs.isEmpty then .nil else .ptr owner)
    have up : (ops [.read 10 0 0,.write 0 2 11] : Code).exec m=some u := by
      simp [ops,Script.exec,Atom.exec,cur,head,lk,base,bk,own,Store.put,Function.update,u,h,SourceSplice.setField]
    obtain ⟨r',read_,word⟩ := fetch ((hp.2 c.addr 1 (by decide)).trans
      (show FingerTree.Code.read m.heap c.addr 1=some (head xs) by simp [FingerTree.Code.read,lk,next]))
    have g := guard_exec z xs owner (by simp [z,Store.put]) own null
    have ev : adoptStep.exec m=some w := by
      simp [adoptStep,advance,up,load,Script.exec,Atom.exec,show u.reg 10=.ptr c.addr from cur,
        show u.heap.lookup c.addr=some r' from read_,word,z,w] at g ⊢
      exact g
    have wp : Cursor w xs owner node root := ⟨by simp [w,z,Store.put,Function.update],own,ch,null,by simp [w,Store.put],held⟩
    obtain ⟨n,run,np,frame,updated⟩ := ih w wp (hp.chain (by decide) (by decide) (by decide) tail)
    have sz : w.size=m.size := congrArg Finset.card hp.1.symm
    refine ⟨n,(Routine.while_step go (adoptStep.sound 0 ev).1 run).mono ?_ (by simp [sz]),np,hp.trans frame,?_⟩
    · change 9+2+(11*xs.length+1) ≤ _
      simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
    · intro i
      rw [updated]
      change (if _ then _ else FingerTree.Code.read h i 2) = _
      rw [SourceSplice.set_read (Finmap.mem_of_lookup_eq_some bk)]
      by_cases he : i=c.base <;> by_cases ht : i∈xs.map Cell.base <;> simp [he,ht]

theorem adopt_runs (xs : List Cell) (m : Mem) (owner node : ℕ) (chain : Chain m.heap 1 xs)
    (held : m.reg 15=head xs) (own : m.reg 11=.ptr owner) (ch : m.reg 12=.ptr node) (null : m.reg 13=.nil) :
    ∃ n, adopt.Runs m n (11*xs.length+6) m.size ∧ n.reg 15=head xs ∧ n.reg 12=.ptr node ∧
      Preserves m.heap n.heap 2 ∧ ∀ i, FingerTree.Code.read n.heap i 2 =
        if i∈xs.map Cell.base then some (.ptr owner) else FingerTree.Code.read m.heap i 2 := by
  let u := m.put 10 (head xs)
  let w := u.put 14 (if xs.isEmpty then .nil else .ptr owner)
  have cur : u.reg 10=head xs := by simp [u,Store.put]
  have chk := guard_exec u xs owner cur own null
  have ev : rewind.exec m=some w := by
    simp [rewind,assign,Script.exec,Atom.exec,Assignment.eval,held,u,w] at chk ⊢
    exact chk
  obtain ⟨n,run,np,frame,updates⟩ := adopt_loop_runs xs w owner node _ ⟨cur,own,ch,null,by simp [w,Store.put],held⟩ chain
  exact ⟨n,(Routine.seq_runs 0 (rewind.sound 0 ev).1 run).mono (by change 4+1+(11*xs.length+1)≤_; omega)
    (by change max m.size m.size≤_; simp),np.2.2.2.2.2,np.2.2.1,frame,updates⟩

end DCH.JoinDelete.Physical.ExtractorMove
