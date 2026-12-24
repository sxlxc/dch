module

public import DCH.Merger.Machine.BridgeRayStationary

/-! Repair a stationary endpoint's directory slot after the other source
is patched. The pivot and both guard registers come from the splice.
Only the inserted block contributes to the variable running time. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def predReg (left : Bool) : Reg := if left then 3 else 4

def chooseStart (g left : Bool) : Code := .branch (.equal 22 6)
  (.branch (.equal (predReg left) 5) (load (header g) (endField left) 22) (assign (.copy (predReg left) 22))) .skip

theorem oriented_tip (left : Bool) (xs : List Cell) : (oriented left xs).head?=tipOf xs left := by
  cases left <;> simp [oriented,tipOf]

theorem choose_run (g left : Bool) (s : Mem) (old prev : Option Cell) (pivot : Cell) (xs : List Cell) (r : ℕ)
    (cur : s.reg 22=word old) (removed : s.reg 6=.ptr pivot.addr) (guard_ : s.reg (predReg left)=word prev)
    (zero : s.reg 5=.nil) (root : s.reg (header g)=.ptr r) (thread : Thread s.heap r xs) :
    ∃ u,(chooseStart g left).exec s=some u ∧ u.heap=s.heap ∧ u.reg 22=word (restart old pivot prev (tipOf xs left)) ∧
      ∀ k,k≠22 → u.reg k=s.reg k := by
  by_cases eq : old.map Cell.addr=some pivot.addr
  · obtain ⟨c,e,hit⟩ := Option.map_eq_some_iff.mp eq
    have yes : (Comparison.equal 22 6).target s=some true := by simp [Comparison.target,cur,removed,e,word,hit]
    cases rfl' : prev with
    | none =>
      let u := s.put 22 (word (tipOf xs left))
      have rd : (load (header g) (endField left) 22 : Code).exec s=some u := read_exec root (endpoint_read thread left)
      have empty : (Comparison.equal (predReg left) 5).target s=some true := by simp [Comparison.target,guard_,rfl',word,zero]
      exact ⟨u,by simp [chooseStart,Script.exec,yes,empty,rd],rfl,by simp [restart,eq,u,Store.put],fun k h => Function.update_of_ne h ..⟩
    | some b =>
      let u := s.put 22 (.ptr b.addr)
      have yes_ : (Comparison.equal (predReg left) 5).target s=some false := by simp [Comparison.target,guard_,rfl',word,zero]
      have cp : (assign (.copy (predReg left) 22) : Code).exec s=some u := by simp [assign,Script.exec,Atom.exec,Assignment.eval,guard_,rfl',word,u]
      exact ⟨u,by simp [chooseStart,Script.exec,yes,yes_,cp],rfl,by simp [restart,eq,u,Store.put,word],fun k h => Function.update_of_ne h ..⟩
  · have no : (Comparison.equal 22 6).target s=some false := by
      cases e : old with
      | none => simp [Comparison.target,cur,e,removed,word]
      | some c =>
        have diff : c.addr≠pivot.addr := by simpa [e] using eq
        simp [Comparison.target,cur,e,removed,word,diff]
    exact ⟨s,by simp [chooseStart,Script.exec,no],rfl,by simpa [restart,eq] using cur,fun _ _ => rfl⟩

def spliceFinger (g left : Bool) : Routine R F := .seq 5 ((beginMove g left).code 5) <|
  .seq 5 (.branch (.equal 36 5) (emptyFinger.code 5) (.seq 5 ((chooseStart g left).code 5) (finger left))) ((finishMove g left).code 5)

def spliceCost (g left : Bool) := moveCost g left+(chooseStart g left).cost+2

def orientedPre (left : Bool) (pre post : List Cell) := if left then pre else post.reverse
def orientedPost (left : Bool) (pre post : List Cell) := if left then post else pre.reverse

theorem orient_splice (left : Bool) (pre xs post : List Cell) :
    oriented left (pre++xs++post)=orientedPre left pre post++oriented left xs++orientedPost left pre post := by
  cases left <;> simp [oriented,orientedPre,orientedPost,List.append_assoc]

/-- The pivot and guard registers are the ordinary output registers of
the source splice. Both orientations also cover an empty endpoint
source, an empty result roof, and deletion at its first or last shell. -/
theorem splice_finger_run (g left : Bool) (s : Mem) (pre post fresh : List Cell) (pivot : Cell)
    (T : List Cell) (r t dir : ℕ) (roof : Thread s.heap r (pre++fresh++post)) (tip : Thread s.heap t T)
    (old : (oriented left (pre++pivot::post)).Pairwise (fun a b => axis left a.point<axis left b.point))
    (new_ : (oriented left (pre++fresh++post)).Pairwise (fun a b => axis left a.point<axis left b.point))
    (apart : ∀ q∈pre++post,q.addr≠pivot.addr)
    (roofHdr : s.reg (header g)=.ptr r) (tipHdr : s.reg (header (!g))=.ptr t) (park : s.reg 38=.ptr dir)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (gone : s.reg 6=.ptr pivot.addr)
    (pred : s.reg (predReg left)=word (orientedPre left pre post).getLast?)
    (cache : read s.heap dir (fingerField g left)=some (word (atTip (oriented left (pre++pivot::post)) left (tipOf T left)).head?)) :
    let next := atTip (oriented left (pre++fresh++post)) left (tipOf T left)
    ∃ u,(spliceFinger g left).Runs s u (spliceCost g left+unit left*fresh.length) s.size ∧
      u.heap=setField s.heap dir (fingerField g left) (word next.head?) ∧ positioned u next ∧
      u.reg 36=word (tipOf T left) ∧ u.reg 38=.ptr dir ∧ ∀ k,repairSafe k → u.reg k=s.reg k := by
  let tip_ := tipOf T left
  let X := oriented left (pre++fresh++post)
  let prior := atTip (oriented left (pre++pivot::post)) left tip_
  let next := atTip X left tip_
  let v := (s.put 22 (word prior.head?)).put 36 (word tip_)
  have frameV (k : Reg) (safe : repairSafe k) : v.reg k=s.reg k := by
    have diff : k≠22 := fun eq => safe.1 (by simp [eq])
    simp [v,Store.put,safe.2,diff]
  have a : (load 38 (fingerField g left) 22 : Code).exec s=some (s.put 22 (word prior.head?)) := read_exec park cache
  have b : (load (header (!g)) (endField left) 36 : Code).exec (s.put 22 (word prior.head?))=some v :=
    read_exec ((Function.update_of_ne (by cases g <;> decide : header (!g)≠22) ..).trans tipHdr) (endpoint_read tip left)
  have init : (beginMove g left).exec s=some v := by simp only [beginMove,Script.exec,a,Option.bind_some,b]
  have alive : dir∈s.heap.keys := Finmap.mem_of_lookup_eq_some (fetch cache).choose_spec.1
  let body := Routine.seq 5 ((chooseStart g left).code 5) (finger left)
  have middle : ∃ u k,(Routine.branch (.equal 36 5) (emptyFinger.code 5) body).Runs v u k s.size ∧
      u.heap=s.heap ∧ positioned u next ∧ u.reg 36=word tip_ ∧ u.reg 38=.ptr dir ∧ (∀ i,repairSafe i → u.reg i=s.reg i) ∧
      k≤emptyFinger.cost+bootCost left+(chooseStart g left).cost+unit left*fresh.length+3 := by
    cases e : tip_ with
    | none =>
      let u := (v.put 22 .nil).put 23 .nil
      have clear : emptyFinger.exec v=some u := rfl
      have stop : (Comparison.equal 36 5).target v=some true := by simp [Comparison.target,v,Store.put,e,word,nil_]
      have go := Routine.branch_runs (P:=emptyFinger.code 5) (Q:=body) stop (Script.sound _ 5 clear).1
      exact ⟨u,_,go.mono le_rfl (by simp [v,Store.size,Store.put]),rfl,
        by simp only [next,atTip,e,Option.map_none,Option.getD_none];exact ⟨rfl,rfl⟩,by simp [u,v,Store.put,e],park,
        fun i h => by
          have a : i≠22 := fun e => h.1 (by simp [e])
          have b : i≠23 := fun e => h.1 (by simp [e])
          simp only [u,Store.put,Function.update_of_ne a,Function.update_of_ne b];exact frameV i h,
        by omega⟩
    | some c =>
      let x := axis left c.point
      let L := orientedPre left pre post
      let R := orientedPost left pre post
      let F := oriented left fresh
      have oldEq : oriented left (pre++pivot::post)=L++pivot::R := by
        simpa [L,R,oriented,List.append_assoc] using orient_splice left pre [pivot] post
      have newEq : X=L++F++R := orient_splice ..
      have away (q : Cell) (m : q∈L++R) : q.addr≠pivot.addr := by
        apply apart q;cases left <;> simp_all [L,R,orientedPre,orientedPost,List.mem_append,or_comm]
      obtain ⟨ys,cut,head_,pos,count⟩ := stationary_suffix left x L pivot R F (oldEq ▸ old) (newEq ▸ new_) away
      have suffix_ : ys<:+X := newEq ▸ cut
      have prev_ : prior=frontier left x (L++pivot::R) := by simp [prior,atTip,e,x,oldEq]
      have future : next=frontier left x ys := by simp [next,atTip,e,newEq,x] at pos ⊢;exact pos.symm
      have header_ : v.reg (header g)=.ptr r := by cases g <;> exact roofHdr
      have pred_ : v.reg (predReg left)=word L.getLast? := by cases left <;> exact pred
      obtain ⟨w,enter,mem,restart_,regs⟩ := choose_run g left v prior.head? L.getLast? pivot (pre++fresh++post) r
        rfl gone pred_ nil_ header_ roof
      have first_ : w.reg 22=word ys.head? := by
        rw [restart_,head_,←prev_,←newEq,oriented_tip]
      have rows := oriented_rows roof left
      obtain ⟨front,split⟩ := suffix_
      have links_ : Links w.heap (field left) (ys.map Cell.addr) .nil := by
        have all_ : Links s.heap (field left) ((front++ys).map Cell.addr) .nil := split ▸ rows.1
        rw [List.map_append,links_append] at all_;exact mem ▸ all_.2
      have tipW : v.reg 36=.ptr c.addr := by simp [v,Store.put,e,word]
      have member : c∈T := by cases left;exact List.mem_of_mem_getLast? e;exact List.mem_of_mem_head? e
      have part : ys.Sublist X := split ▸ List.sublist_append_right front _
      obtain ⟨u,walk,heap,where_,safe⟩ := finger_run left c ys w links_ (fun q h => mem ▸ rows.2 q (part.subset h))
        first_ ((regs 36 (by decide)).trans tipW) (mem ▸ Chain.hasPayload tip.cells member)
        ((regs 5 (by decide)).trans nil_) ((regs 19 (by decide)).trans zero)
      have step := Routine.seq_runs 5 (Script.sound _ 5 enter).1 walk
      have yes : (Comparison.equal 36 5).target v=some false := by simp [Comparison.target,tipW,show v.reg 5=.nil from nil_]
      have go := Routine.branch_runs (P:=emptyFinger.code 5) (Q:=body) yes step
      have len : F.length=fresh.length := by cases left <;> simp [F,oriented]
      have le := Nat.mul_le_mul_left (unit left) (count.trans_eq len)
      exact ⟨u,_,go.mono le_rfl (by have n : w.size=s.size := congrArg (fun h => h.keys.card) mem;change max s.size (max s.size w.size)≤s.size;simp [n]),
        heap.trans mem,future ▸ where_,(safe 36 (by unfold fingerSafe;decide)).trans ((regs _ (by decide)).trans tipW),
        (safe 38 (by unfold fingerSafe;decide)).trans ((regs _ (by decide)).trans park),fun i h => (safe i h.1).trans
        ((regs i (fun e => h.1 (by simp [e]))).trans (frameV i h)),by dsimp only [x] at le;omega⟩
  obtain ⟨u,k,run,heap,where_,end_,row,frame_,pay⟩ := middle
  have final : (finishMove g left).exec u=some {u with heap:=setField u.heap dir (fingerField g left) (u.reg 22)} := putField_exec row (heap ▸ alive)
  have go := Routine.seq_runs 5 (Script.sound _ 5 init).1 (Routine.seq_runs 5 run (Script.sound _ 5 final).1)
  exact ⟨_,go.mono (by dsimp only [spliceCost,moveCost];omega) (by have n : u.size=s.size := congrArg (fun h => h.keys.card) heap;simp [n]),
    by change setField u.heap dir (fingerField g left) (u.reg 22)=setField s.heap dir (fingerField g left) (word next.head?);rw [heap,where_.1],
    where_,end_,row,frame_⟩

end DCH.Merger.Physical.BridgeCode.RayScan
