module

public import DCH.Merger.Machine.ClippedSampleStack
import Mathlib.Tactic

/-! Emit the projected left endpoint and the two possible strict crossings
in the exact order of the local clipped array. The temporary list accumulates
the reverse of the emitted stream. No heap traversal is implicit in emission. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SpliceView SharedHandle SharedHandle.ContactPartners
open scoped Classical

structure HitPorts where
  x : Reg
  y : Reg
  d : Reg
  flag : Reg
  reserved : ∀i∈[x,y,d,flag],i≠156 ∧ i≠183

def leftHit : HitPorts := ⟨150,151,152,153,by
  intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> decide⟩
def rightHit : HitPorts := ⟨187,188,189,190,by
  intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> decide⟩
def HitPorts.Reads (g : HitPorts) (s : Mem) (o : Option Point) := HitRegs s g.x g.y g.d g.flag o

def emitHit (g : HitPorts) : Routine R F :=
  .branch (.equal g.flag 19) (.skip R F) (pushSample g.x g.y g.d)

private theorem emit_hit (s : Mem) {ps base} (stack : SampleStack s ps base) (g : HitPorts) (o : Option Point)
    (hit : g.Reads s o) (zero : s.reg 19=.scalar 0) :
    ∃t,(emitHit g).Runs s t 12 (s.size+o.toList.length) ∧ t.size=s.size+o.toList.length ∧
      Nonempty (SampleStack t (o.toList++ps) base) ∧ Grows s.heap t.heap ∧ ∀j : Reg,j≠156 → j≠183 → t.reg j=s.reg j := by
  cases o with
  | none =>
    have test : (Comparison.equal g.flag 19).target s=some true := by simp [Comparison.target,hit.present,zero]
    have run := Routine.branch_runs (Q:=pushSample g.x g.y g.d) test (Routine.skip_runs s)
    exact ⟨s,run.mono (by decide) (by simp),by simp,by simpa using (Nonempty.intro stack),
      .refl _,fun _ _ _ => rfl⟩
  | some p =>
    have test : (Comparison.equal g.flag 19).target s=some false := by norm_num [Comparison.target,hit.present,zero]
    obtain ⟨v,at_,vx,vy,vd⟩ := hit.coords p rfl
    obtain ⟨t,exec,sz,next,grow,keep⟩ := push_sample s stack v at_ g.x g.y g.d (g.reserved _ (by simp)).2
      (g.reserved _ (by simp)).2 (g.reserved _ (by simp)).2 vx vy vd
    have run := Routine.branch_runs (P:=Routine.skip R F) test exec
    exact ⟨t,run.mono le_rfl (by simp),sz,by simpa using next,grow,keep⟩

def emitBoth (a b : HitPorts) := Routine.seq 5 (emitHit a) (emitHit b)

private theorem emit_both (s : Mem) {ps base} (stack : SampleStack s ps base) (a b : HitPorts) {l r : Option Point}
    (left : a.Reads s l) (right : b.Reads s r) (zero : s.reg 19=.scalar 0) :
    ∃t,(emitBoth a b).Runs s t 25 (s.size+l.toList.length+r.toList.length) ∧ t.size=s.size+l.toList.length+r.toList.length ∧
      Nonempty (SampleStack t (r.toList++(l.toList++ps)) base) ∧ Grows s.heap t.heap ∧ ∀j : Reg,j≠156 → j≠183 → t.reg j=s.reg j := by
  obtain ⟨u,one,sz,⟨middle⟩,growth,keep⟩ := emit_hit s stack a l left zero
  have retained (i : Reg) (mem : i∈[b.x,b.y,b.d,b.flag]) : u.reg i=s.reg i := keep i (b.reserved i mem).1 (b.reserved i mem).2
  obtain ⟨t,two,size,whole,grows,held⟩ := emit_hit u middle b r
    (right.copy (retained _ (by simp)) (retained _ (by simp)) (retained _ (by simp)) (retained _ (by simp)))
    ((keep 19 (by decide) (by decide)).trans zero)
  exact ⟨t,(Routine.seq_runs 5 one two).mono le_rfl (by omega),by omega,whole,growth.trans grows,
    fun i a b => (held i a b).trans (keep i a b)⟩

def emitOrdered : Routine R F := .branch (.equal 169 19) (emitBoth leftHit rightHit) (emitBoth rightHit leftHit)

private theorem reverse_opt (o : Option Point) : o.toList.reverse=o.toList := by cases o <;> rfl

theorem emit_ordered (s : Mem) {ps base} (stack : SampleStack s ps base) {l r : Option Point}
    (a : leftHit.Reads s l) (b : rightHit.Reads s r)
    (flag : s.reg 169=.scalar (if reversedCrossings l r then 1 else 0)) (zero : s.reg 19=.scalar 0) :
    let pts := sortPair l r
    ∃t,emitOrdered.Runs s t 26 (s.size+pts.length) ∧ t.size=s.size+pts.length ∧
      Nonempty (SampleStack t (pts.reverse++ps) base) ∧ Grows s.heap t.heap ∧ ∀j : Reg,j≠156 → j≠183 → t.reg j=s.reg j := by
  have sorted := order_crossings l r
  cases flip : reversedCrossings l r with
  | false =>
    have eq : sortPair l r=l.toList++r.toList := by simpa only [flip,Bool.false_eq_true,↓reduceIte] using sorted.symm
    have test : (Comparison.equal 169 19).target s=some true := by simp [Comparison.target,flag,zero,flip]
    obtain ⟨t,one,sz,stack',grows,keep⟩ := emit_both s stack leftHit rightHit a b zero
    exact ⟨t,(Routine.branch_runs (Q:=emitBoth rightHit leftHit) test one).mono le_rfl (by simp [eq,Nat.add_assoc]),
      by simp [sz,eq,Nat.add_assoc],by simpa [eq,reverse_opt,List.append_assoc] using stack',grows,keep⟩
  | true =>
    have eq : sortPair l r=r.toList++l.toList := by simpa only [flip,↓reduceIte] using sorted.symm
    have test : (Comparison.equal 169 19).target s=some false := by norm_num [Comparison.target,flag,zero,flip]
    obtain ⟨t,one,sz,stack',grows,keep⟩ := emit_both s stack rightHit leftHit b a zero
    exact ⟨t,(Routine.branch_runs (P:=emitBoth leftHit rightHit) test one).mono le_rfl (by simp [eq,Nat.add_assoc]),
      by simp [sz,eq,Nat.add_assoc],by simpa [eq,reverse_opt,List.append_assoc] using stack',grows,keep⟩

def sourceProjection (side : Bool) : Code :=
  .seq (getX 154 164) <| .seq (getY 154 165) <| .seq (edgeOwner side 154) projectionValues

private theorem source_projection (s : Mem) {side a m addr} (left : EdgeEnd s.heap side a m addr)
    (pa : s.reg 154=.ptr a.addr) (nil_ : s.reg 5=.nil) (eqs : ∀k∈m.owner,Equation s.heap addr k) :
    let v := projected m
    ∃t,(sourceProjection side).exec s=some t ∧ t.heap=s.heap ∧ t.reg 184=.scalar v.x ∧ t.reg 185=.scalar v.y ∧ t.reg 186=.scalar v.d ∧
      ∀j : Reg,j.val<164 → t.reg j=s.reg j := by
  let x := (s.put 164 (.ptr a.base)).put 164 (.scalar a.point.1)
  let y := (x.put 165 (.ptr a.base)).put 165 (.scalar a.point.2)
  have x_ : (getX 154 164).exec s=some x := getX_exec left.payload pa
  have y_ : (getY 154 165).exec x=some y := getY_exec left.payload pa
  have route : EdgeEnd y.heap side a m addr := left
  obtain ⟨u,owner,h,own,keep⟩ := edge_owner_exec y route 154 pa
  have px : u.reg 164=.scalar m.p.1 := (keep 164 (by decide)).trans (by change Word.scalar a.point.1=_;rw [left.point])
  have py : u.reg 165=.scalar m.p.2 := (keep 165 (by decide)).trans (by change Word.scalar a.point.2=_;rw [left.point])
  obtain ⟨t,values,heap,vx,vy,vd,held⟩ := projection_values u m addr px py ((keep 5 (by decide)).trans nil_) own (fun k mem => h ▸ eqs k mem)
  refine ⟨t,by simp only [sourceProjection,Script.exec,x_,Option.bind_some,y_,owner,values],heap.trans h,vx,vy,vd,?_⟩
  intro j low
  have distant (i : Fin 192) (large : 164 ≤ i.val) : j≠i := fun e => (low.trans_le large).ne (congrArg Fin.val e)
  have a : j≠164 := distant _ (by decide)
  have b : j≠165 := distant _ (by decide)
  have clear : j∉([184,185,186,187] : List Reg) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨distant _ (by decide),distant _ (by decide),distant _ (by decide),distant _ (by decide)⟩
  exact (held j clear).trans ((keep j (distant _ (by decide))).trans (by simp [y,x,Store.put,a,b]))

def emitProjection (side : Bool) := Routine.seq 5 ((sourceProjection side).code 5) (pushSample 184 185 186)

def emitEdge (side : Bool) : Routine R F :=
  .seq 5 (emitProjection side) <| .seq 5 ((edgeHits side).code 5) emitOrdered

def emitCost (side : Bool) := (sourceProjection side).cost+1+11+1+(edgeHits side).cost+1+26

/-- One linked source edge generates exactly its `cutSamples`, including
the singleton self edge. Every emitted point has one newly allocated row. -/
theorem emit_edge (s : Mem) {ps base} (stack : SampleStack s ps base) {side a b m n addr}
    (left : EdgeEnd s.heap side a m addr) (right : EdgeEnd s.heap side b n addr)
    (pa : s.reg 154=.ptr a.addr) (pb : s.reg 155=.ptr b.addr) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (eqs : ∀k,m.owner=some k ∨ n.owner=some k → Equation s.heap addr k) :
    let out := cutSamples (m,n)
    ∃t,(emitEdge side).Runs s t (emitCost side) (s.size+out.length) ∧ t.size=s.size+out.length ∧
      Nonempty (SampleStack t (out.reverse++ps) base) ∧ Grows s.heap t.heap ∧
      ∀i : Reg,i.val<164 → i∉[150,151,152,153,156] → t.reg i=s.reg i := by
  obtain ⟨u,one,h₁,x,y,d,hold⟩ := source_projection s left pa nil_ fun k m => eqs k (.inl m)
  have us : SampleStack u ps base := ⟨stack.rows,stack.values,(hold 156 (by decide)).trans stack.top,h₁ ▸ stack.stored,stack.distinct,h₁ ▸ stack.baseLive,stack.private_⟩
  obtain ⟨v,two,vSize,⟨vs⟩,growth,keep⟩ := push_sample u us (projected m) (projected_at _) 184 185 186
    (by decide) (by decide) (by decide) x y d
  have g : Grows s.heap v.heap := h₁ ▸ growth
  obtain ⟨a'⟩ := g.endpoint left
  obtain ⟨b'⟩ := g.endpoint right
  have low (i : Reg) (bound : i.val<164) (off : i≠156) : v.reg i=s.reg i :=
    (keep i off (by intro e;subst i;contradiction)).trans (hold i bound)
  obtain ⟨w,three,h₃,l,r,order,carry⟩ := edge_hits v a' b' ((low 154 (by decide) (by decide)).trans pa)
    ((low 155 (by decide) (by decide)).trans pb) ((low 5 (by decide) (by decide)).trans nil_)
    ((low 19 (by decide) (by decide)).trans zero) fun k mem => g.equation (eqs k mem)
  have ws : SampleStack w (m.project::ps) base := ⟨vs.rows,vs.values,(carry 156 (by decide) (by decide)).trans vs.top,h₃ ▸ vs.stored,vs.distinct,h₃ ▸ vs.baseLive,vs.private_⟩
  obtain ⟨t,four,tSize,vals,frame,done_⟩ := emit_ordered w ws l r order
    ((carry _ (by decide) (by decide)).trans ((low 19 (by decide) (by decide)).trans zero))
  have first := Routine.seq_runs 5 (((sourceProjection side).sound 5 one).1) two
  have finish := Routine.seq_runs 5 (((edgeHits side).sound 5 three).1) four
  have run := Routine.seq_runs 5 first finish
  have su : u.size=s.size := congrArg (fun h => h.keys.card) h₁
  have sw : w.size=v.size := congrArg (fun h => h.keys.card) h₃
  refine ⟨t,run.mono (by dsimp only [emitCost];omega) ?_,?_,?_,g.trans (h₃ ▸ frame),?_⟩
  · simp only [cutSamples,markedEdge,List.length_cons]
    omega
  · simp only [cutSamples,markedEdge,List.length_cons]
    omega
  · simpa [cutSamples,markedEdge,List.append_assoc] using vals
  · intro i bound clear
    have ne : i≠156 := fun e => clear (by simp [e])
    have dis : i∉([150,151,152,153] : List Reg) := fun mem => clear (List.mem_append_left [156] mem)
    exact (done_ _ ne (by intro e;subst i;contradiction)).trans ((carry i (by omega) dis).trans (low i bound ne))

end DCH.Merger.Physical.PaperReplace.ClippedLookup
