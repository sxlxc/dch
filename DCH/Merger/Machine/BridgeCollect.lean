module

public import DCH.Merger.Machine.BridgeOutput
public import DCH.Merger.Machine.BridgeOwners

/-! Traverse precisely the fresh interval bounded by the two old public
neighbors. The heap costs one transferred node per reported point and
returns to its previous extent when the caller consumes that list. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice SharedHandle SharedHandle.Creation Alignment
open scoped Classical

def SourcePred.lift {h k : Storage} {I loc p} (r : SourcePred h I loc p)
    (copy : ∀ a f v,read h a f=some v → read k a f=some v) : SourcePred k I loc p where
  cell := r.cell
  prior := r.prior
  owns := r.owns
  selected := by
    have x := r.selected
    cases eq : chooseSide I p <;> rw [eq] at x <;> first | exact copy _ _ _ x | exact ⟨copy _ _ _ x.1,copy _ _ _ x.2⟩
  prev := copy _ _ _ r.prev
  ref q hq := copy _ _ _ (r.ref q hq)
  geom := r.geom

theorem incoming_copy {h k : Storage} {I loc} (links : Incoming h I loc)
    (copy : ∀ a f v,read h a f=some v → read k a f=some v) : Incoming k I loc := by
  intro p hp
  obtain ⟨e,v,g⟩ := links p hp
  exact ⟨e,copy _ _ _ v,g⟩

def collecting (s : Mem) : Prop := s.reg 18=.scalar (if s.reg 0=s.reg 1 then 0 else 1)

theorem collect_arc {I : Inputs} {base : Storage} (loc : Point→ℕ)
    (injective : Set.InjOn loc (upperVertices I.points)) (links : Incoming base I loc)
    (source : ∀ q∈I.visible,Nonempty (SourcePred base I loc q)) (pre arc post : List Point)
    (eq : I.visible=pre++arc++post) (s : Mem) (ids acc : List ℕ) (al : Publish.Allocated base s.heap ids)
    (ns : Nodes (interface collect) s.heap (s.reg 2) ids acc) (current : s.reg 0=Publish.encode loc (pre++arc).getLast?)
    (stop : s.reg 1=Publish.encode loc pre.getLast?) (zero : s.reg 19=.scalar 0) (nil_ : s.reg 5=.nil) (flag : collecting s) :
    ∃ u js,collect.Runs s u (arc.length*(emitCost+2)+1) (s.size+arc.length) ∧ Publish.Allocated base u.heap js ∧
      Nodes (interface collect) u.heap (u.reg 2) js (arc.map loc++acc) ∧ u.reg 1=s.reg 1 ∧ u.reg 3=s.reg 3 ∧ u.reg 5=s.reg 5 ∧ u.reg 19=s.reg 19 := by
  induction arc using List.reverseRecOn generalizing post s ids acc with
  | nil =>
    have same : s.reg 0=s.reg 1 := by simpa [stop] using current
    have no : (Comparison.less 19 18).target s=some false := by simp [Comparison.target,zero,show s.reg 18=.scalar 0 by simpa [collecting,same] using flag]
    exact ⟨s,ids,by simpa [collect] using (Routine.while_done (body:=emitOne) (reg:=5) no),al,by simpa using ns,rfl,rfl,rfl,rfl⟩
  | append_singleton arc q ih =>
    have cut : I.visible=(pre++arc)++q::post := by simpa [List.append_assoc] using eq
    have member : q∈I.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
    have cp : s.reg 0=.ptr (loc q) := by simpa [Publish.encode,List.append_assoc] using current
    have apart : s.reg 0≠s.reg 1 := by
      rw [cp,stop]
      cases k : pre.getLast? with
      | none => simp [Publish.encode]
      | some v =>
        have vm : v∈pre++arc := List.mem_append_left _ (List.mem_of_getLast? k)
        have before : v∈I.visible := cut ▸ List.mem_append_left _ vm
        have ord := upperChain_increasing I.points
        change I.visible.Pairwise _ at ord
        rw [cut] at ord
        have lt := (List.pairwise_append.mp ord).2.2 v vm q List.mem_cons_self
        intro e
        have addr : loc q=loc v := by simpa [Publish.encode] using e
        exact lt.ne (congrArg Prod.fst (injective (mem_upperChain.mp before) (mem_upperChain.mp member) addr.symm))
    have go : (Comparison.less 19 18).target s=some true := by
      norm_num [Comparison.target,zero,show s.reg 18=.scalar 1 by simpa [collecting,apart] using flag]
    have copy (a f v) (rd : read base a f=some v) := VisibleFlags.allocated_read al rd
    obtain ⟨row⟩ := source q member
    have step := backward_exec (row.lift copy) (incoming_copy links copy) member cp nil_ (Publish.previous_of_cut cut)
    obtain ⟨t,i,first,al',ns',size,cur',stop',guard',nil',zero',flag'⟩ := emit_one s cp step collect al ns
    obtain ⟨u,js,tail,allocated,results,s1,s3,s5,s19⟩ := ih (q::post) cut t (i::ids) (loc q::acc) al' ns' cur' (stop'.trans stop)
      (zero'.trans zero) (nil'.trans nil_) (by simpa [collecting,cur',stop'] using flag')
    have run := Routine.while_step go first tail
    refine ⟨u,js,run.mono ?_ ?_,allocated,by simpa [List.append_assoc] using results,s1.trans stop',s3.trans guard',s5.trans nil',s19.trans zero'⟩
    · simp [Nat.add_mul];omega
    · simp [size];omega

def collectProgram : Routine R F := .seq 5 (checkEnd.code 5) collect

theorem publish_local {I : Inputs} {base : Storage} (loc : Point→ℕ)
    (injective : Set.InjOn loc (upperVertices I.points)) (links : Incoming base I loc)
    (source : ∀ q∈I.visible,Nonempty (SourcePred base I loc q)) (pre arc post : List Point)
    (eq : I.visible=pre++arc++post) (s : Mem) (heap : s.heap=base)
    (current : s.reg 0=Publish.encode loc (pre++arc).getLast?) (stop : s.reg 1=Publish.encode loc pre.getLast?)
    (zero : s.reg 19=.scalar 0) (nil_ : s.reg 5=.nil) (empty : s.reg 2=.nil) :
    ∃ u js,collectProgram.Runs s u (checkEnd.cost+1+(arc.length*(emitCost+2)+1)) (s.size+arc.length) ∧
      Publish.Allocated base u.heap js ∧ Nodes (interface collect) u.heap (u.reg 2) js (arc.map loc) ∧ u.reg 1=s.reg 1 ∧ u.reg 3=s.reg 3 ∧ u.reg 5=s.reg 5 ∧ u.reg 19=s.reg 19 := by
  let t := s.put 18 (.scalar (if s.reg 0=s.reg 1 then 0 else 1))
  have first := (checkEnd.sound 5 (checked s)).1
  have nd : Nodes (interface collect) t.heap (t.reg 2) [] [] := empty ▸ Nodes.nil
  obtain ⟨u,ns,walk,owned,nodes,s1,s3,s5,s19⟩ := collect_arc loc injective links source pre arc post eq t [] [] (heap ▸ .nil) nd
    current stop zero nil_ (by simp [collecting,t,Store.put,Function.update])
  refine ⟨u,ns,(Routine.seq_runs 5 first walk).mono le_rfl ?_,owned,by simpa using nodes,s1,s3,s5,s19⟩
  simp [t,Store.size,Store.put]

end DCH.Merger.Physical.BridgeCode
