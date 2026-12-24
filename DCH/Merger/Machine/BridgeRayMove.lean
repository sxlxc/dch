module

public import DCH.Merger.Machine.BridgeRayFinger

/-! Repair the ray finger when its endpoint's source has just shrunk.
The implementation reads its old finger from a permanent four-slot row
and its new tip from the source header. Every scanned input is paid by
the directional potential, including an edit with no public output. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def fingerField (g left : Bool) : Fin 9 := if g then (if left then 7 else 6) else (if left then 4 else 3)

def beginMove (g left : Bool) : Code := .seq (load 38 (fingerField g left) 22) (load (header (!g)) (endField left) 36)
def emptyFinger : Code := .seq (assign (.clear 22)) (assign (.clear 23))
def finishMove (g left : Bool) := putField 38 (fingerField g left) 22
def moving (g left : Bool) : Routine R F := .seq 5 ((beginMove g left).code 5) <|
  .seq 5 (.branch (.equal 36 5) (emptyFinger.code 5) (finger left)) ((finishMove g left).code 5)

def moveCost (g left : Bool) := (beginMove g left).cost+bootCost left+emptyFinger.cost+(finishMove g left).cost+4

theorem oriented_rows {h : Storage} {root xs} (m : Thread h root xs) (left : Bool) :
    Links h (field left) ((oriented left xs).map Cell.addr) .nil ∧ ∀ c∈oriented left xs,HasPayload h c := by
  cases left
  · exact ⟨by simpa [oriented,field] using m.backward.2,fun c mem => Chain.hasPayload m.cells (List.mem_reverse.mp mem)⟩
  · exact ⟨m.forward.2,fun c mem => Chain.hasPayload m.cells mem⟩

theorem oriented_sort {S : Finset Point} {xs : List Cell} (points : xs.map Cell.point=UpperChain S) (left : Bool) :
    (oriented left xs).Pairwise (fun a b => axis left a.point<axis left b.point) := by
  have order : xs.Pairwise (fun a b => a.point.1<b.point.1) :=
    (List.pairwise_map (R:=fun a b : Point => a.1<b.1)).mp (points ▸ upperChain_increasing S)
  cases left;simpa only [oriented,Bool.false_eq_true,ite_false,List.pairwise_reverse,axis,neg_lt_neg_iff] using order;exact order

theorem inward {A B : Finset Point} {old new_ : Point} (shrink : upperClosure B⊆upperClosure A) (left : Bool)
    (endpoint_ : endpoint (UpperChain A) left=some old) (live : new_∈B) : axis left old≤axis left new_ := by
  have extreme := ((endpoint_spec ..).mp endpoint_).2
  obtain ⟨prior,m,le⟩ := reachable_shrinks shrink (show reachable B left new_ from ⟨new_,live,le_rfl⟩)
  have low : axis left old≤axis left prior := by cases left;exact neg_le_neg (extreme prior m);exact extreme prior m
  exact low.trans le

def repairSafe (k : Reg) := fingerSafe k ∧ k≠36

def atTip (xs : List Cell) (left : Bool) (o : Option Cell) := (o.map (fun q => frontier left (axis left q.point) xs)).getD []

theorem moving_run {I : Inputs} {d : Bool} {p : Point} {fresh : List Point} (legal : LegalReplace I d p fresh)
    (g left : Bool) (other : g≠d) (old : Point) (oldEnd : endpoint (UpperChain (I.side (!g)).toFinset) left=some old)
    (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ i,Thread s.heap (roots i) (xs i))
    (pts : ∀ i,(xs i).map Cell.point=UpperChain ((I.replace d p fresh).side i).toFinset)
    (gp : GeneralPosition (I.replace d p fresh).points) (ex : exclusive (I.replace d p fresh))
    (root : s.reg (header (!g))=.ptr (roots (!g))) (dir : ℕ) (park : s.reg 38=.ptr dir)
    (cursor : read s.heap dir (fingerField g left)=some (word (frontier left (axis left old) (oriented left (xs g))).head?))
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let J := I.replace d p fresh
    let next := atTip (oriented left (xs g)) left (tipOf (xs (!g)) left)
    ∃ t k,(moving g left).Runs s t k s.size ∧ k+(credits J g left).card*unit left≤moveCost g left+(credits I g left).card*unit left ∧
      t.heap=setField s.heap dir (fingerField g left) (word next.head?) ∧ positioned t next ∧
      t.reg 36=word (tipOf (xs (!g)) left) ∧ t.reg 38=.ptr dir ∧ ∀ k,repairSafe k → t.reg k=s.reg k := by
  let J := I.replace d p fresh
  let X := oriented left (xs g)
  let oldX := axis left old
  let pre := frontier left oldX X
  let tip := tipOf (xs (!g)) left
  let v := (s.put 22 (word pre.head?)).put 36 (word tip)
  have frameV (k : Reg) (safe : repairSafe k) : v.reg k=s.reg k := by
    have diff : k≠22 := fun eq => safe.1 (by simp [eq])
    simp [v,Store.put,safe.2,diff]
  have fixed : J.side g=I.side g := by cases g <;> cases d <;> simp_all [J,Inputs.side,Inputs.replace,Inputs.write]
  have shrunk : upperClosure (J.side (!g)).toFinset⊆upperClosure (I.side (!g)).toFinset := by
    cases d <;> cases g <;> first | exact Set.Subset.rfl | exact legal.shrinking
  have hroot : (s.put 22 (word pre.head?)).reg (header (!g))=.ptr (roots (!g)) := (Function.update_of_ne (by cases g <;> decide : header (!g)≠22) ..).trans root
  have a : (load 38 (fingerField g left) 22 : Code).exec s=some (s.put 22 (word pre.head?)) := read_exec park cursor
  have b : (load (header (!g)) (endField left) 36 : Code).exec (s.put 22 (word pre.head?))=some v := read_exec hroot (endpoint_read (threads _) left)
  have read_ : (beginMove g left).exec s=some v := by simp only [beginMove,Script.exec,a,Option.bind_some,b]
  have alive : dir∈s.heap.keys := Finmap.mem_of_lookup_eq_some (fetch cursor).choose_spec.1
  let W := atTip X left tip
  have entry : ∃ u k,(Routine.branch (.equal 36 5) (emptyFinger.code 5) (finger left)).Runs v u k s.size ∧ u.heap=s.heap ∧ positioned u W ∧
      u.reg 36=word tip ∧ u.reg 38=.ptr dir ∧ (∀ i,repairSafe i → u.reg i=s.reg i) ∧ k+(credits J g left).card*unit left≤
      bootCost left+emptyFinger.cost+1+(credits I g left).card*unit left := by
    cases e : tip with
    | none =>
      let u := (v.put 22 .nil).put 23 .nil
      have clear : emptyFinger.exec v=some u := rfl
      have stop : (Comparison.equal 36 5).target v=some true := by simp [Comparison.target,v,Store.put,e,word,nil_]
      have go := Routine.branch_runs (P:=emptyFinger.code 5) (Q:=finger left) stop (Script.sound _ 5 clear).1
      have drop := settle legal g left ∅ (Finset.empty_subset _)
      have le : (credits J g left).card≤(credits I g left).card := by simpa only [Finset.card_empty,Nat.zero_add,other,ite_false,Nat.add_zero] using drop
      exact ⟨u,_,go.mono le_rfl (by simp [v,Store.size,Store.put]),rfl,by simp only [W,atTip,e,Option.map_none,Option.getD_none];exact ⟨rfl,rfl⟩,
        by simp [u,v,Store.put,e],park,
        fun i h => by
          have a : i≠22 := fun e => h.1 (by simp [e])
          have b : i≠23 := fun e => h.1 (by simp [e])
          simp only [u,Store.put,Function.update_of_ne a,Function.update_of_ne b];exact frameV i h,
        by have := Nat.mul_le_mul_right (unit left) le;omega⟩
    | some c =>
      have present : (Comparison.equal 36 5).target v=some false := by simp [Comparison.target,v,Store.put,e,word,nil_]
      have member : c∈xs (!g) := by cases left;exact List.mem_of_mem_getLast? e;exact List.mem_of_mem_head? e
      have cend : endpoint (UpperChain (J.side (!g)).toFinset) left=some c.point := by rw [←tip_point (pts _) left];change tip.map Cell.point=some c.point;rw [e];rfl
      have cv := upperVertices_subset _ ((endpoint_spec ..).mp cend).1
      have nesting := inward shrunk left oldEnd cv
      have pos : W=frontier left (axis left c.point) pre := by simp only [W,atTip,e,Option.map_some,Option.getD_some];exact (frontier_advance nesting X).symm
      obtain ⟨rows,data⟩ := oriented_rows (threads g) left
      obtain ⟨pref,cut⟩ := frontier_suffix left oldX X
      have field_ : Links s.heap (field left) (pre.map Cell.addr) .nil := by
        have total : Links s.heap (field left) ((pref++pre).map Cell.addr) .nil := cut ▸ rows
        rw [List.map_append,links_append] at total;exact total.2
      have sub : pre.Sublist X := frontier_sublist ..
      have tipW : v.reg 36=.ptr c.addr := by simp [v,Store.put,e,word]
      obtain ⟨u,loop_,heap,position,regs⟩ := finger_run left c pre v field_ (fun q m => data q (sub.subset m))
        rfl tipW (Chain.hasPayload (threads _).cells member) nil_ zero
      have go := Routine.branch_runs (P:=emptyFinger.code 5) (Q:=finger left) present loop_
      have point (q : Cell) (m : q∈X) : q.point∈(J.side g).toFinset := by
        have inList : q∈xs g := by cases left;exact List.mem_reverse.mp m;exact m
        exact upperVertices_subset _ (mem_upperChain.mp (pts _ ▸ List.mem_map_of_mem (f:=Cell.point) inList))
      have split (q : Cell) (m : q∈X) : q.point.1≠c.point.1 := by
        have dis : Disjoint (J.side g).toFinset (J.side (!g)).toFinset := by cases g;exact ex;exact ex.symm
        have real := point q m
        intro eq
        exact Finset.disjoint_left.mp dis real (gp.columns (side_union J g ▸ Finset.mem_union_left _ real) (side_union J g ▸ Finset.mem_union_right _ cv) eq ▸ cv)
      have pay := advance_budget legal g left X (fun q m => fixed ▸ point q m) (oriented_sort (pts g) left)
        old c.point (upperVertices_subset _ ((endpoint_spec ..).mp oldEnd).1) cend split
      change (crossed left (axis left c.point) pre).length+(credits J g left).card≤_ at pay
      simp only [ite_eq_right other,Nat.add_zero] at pay
      have money := Nat.mul_le_mul_right (unit left) pay
      rw [Nat.add_mul,Nat.mul_comm (crossed left (axis left c.point) pre).length] at money
      refine ⟨u,_,go.mono le_rfl (by simp [v,Store.size,Store.put]),heap,pos ▸ position,
        (regs 36 (by unfold fingerSafe;decide)).trans tipW,(regs 38 (by unfold fingerSafe;decide)).trans park,fun i h => (regs i h.1).trans (frameV i h),by omega⟩
  obtain ⟨u,k,act,heap,where_,tip_,idx,frame_,pay⟩ := entry
  have final : (finishMove g left).exec u=some {u with heap:=setField u.heap dir (fingerField g left) (u.reg 22)} := putField_exec idx (heap ▸ alive)
  have go := Routine.seq_runs 5 (Script.sound _ 5 read_).1 (Routine.seq_runs 5 act (Script.sound _ 5 final).1)
  exact ⟨_,_,go.mono le_rfl (by have us : u.size=s.size := congrArg (fun h => h.keys.card) heap;simp [us]),
    by dsimp only [moveCost];dsimp only [J] at pay;omega,by change setField u.heap dir (fingerField g left) (u.reg 22)=setField s.heap dir (fingerField g left) (word W.head?);rw [heap,where_.1],where_,tip_,idx,frame_⟩

end DCH.Merger.Physical.BridgeCode.RayScan
