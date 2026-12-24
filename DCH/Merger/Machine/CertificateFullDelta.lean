module

public import DCH.Merger.Machine.CertificateOverlay
public import DCH.Merger.Machine.CertificateRequestHarvest

/-! Full finite-event replacement from original source threads, covering
one-ended edits as well as interior edits. The old keys come from the
resident archive. The new keys are produced by the physical overlay. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice Overlay Set CertificateEventDelta
open scoped Classical

def finiteTags (I : Inputs) := I.eventSet.filter fun z => z.tag=.finite

structure FiniteArchive (h : Storage) (K : Inputs) (S : Finset Point) (rows : List Row) : Prop where
  stream : Stream h rows
  order : Ordered rows
  distinct : (addresses rows).Nodup
  tags : ((labelled S rows).map Prod.snd).toFinset=finiteTags K

private theorem tags_del {S : Finset Point} {xs ys : List Row} (xo : Ordered xs) (yo : Ordered ys) :
    ((labelled S (changed xs ys)).map Prod.snd).toFinset=
      ((labelled S xs).map Prod.snd).toFinset \ ((labelled S ys).map Prod.snd).toFinset ∧
    ((labelled S (changed xs ys)).map Prod.snd).Nodup := by
  have inj : Function.Injective (atColumn S) := fun _ _ h => congrArg (fun z : Tagged => z.point.1) h
  obtain ⟨nd,mem⟩ := changed_columns xs ys xo yo
  simp only [labelled_keys]
  constructor
  · ext z
    simp only [Finset.mem_sdiff,List.mem_toFinset,List.mem_map,mem]
    grind
  · exact nd.map inj

theorem FiniteArchive.extract {I J : Inputs} (s : Mem) {S xs ys} (prior : FiniteArchive s.heap I S xs)
    (now : FiniteArchive s.heap J S ys) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (oldH : s.reg 36=Incidence.head xs) (newH : s.reg 38=Incidence.head ys) :
    ∃ t,Queues s t S xs ys (finiteTags I \ finiteTags J) (finiteTags J \ finiteTags I) := by
  obtain ⟨t,run,keys,hd,links,hd',links',frame,n,z,p,r,_⟩ := both_run s xs ys prior.order now.order prior.stream now.stream
    prior.distinct now.distinct nul zero oldH newH
  obtain ⟨lost,once⟩ := tags_del (S:=S) prior.order now.order
  obtain ⟨fresh,once'⟩ := tags_del (S:=S) now.order prior.order
  rw [prior.tags,now.tags] at lost fresh
  exact ⟨t,run,keys,hd,links,hd',links',frame,n,z,p,r,lost,fresh,once,once'⟩

theorem finite_names {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (dis : exclusive I)
    (dir : Bool) {S T : Finset Point} (fixed : (I.side (!dir)).toFinset=S) (other : (I.side dir).toFinset=T)
    {xs : List Row} (geo : ∀ x,x∈xs.map Prod.snd ↔ Graph (edges (UpperChain S)) (x,roof (UpperChain S) x) ∧
      Graph (edges (UpperChain T)) (x,roof (UpperChain S) x)) : ((labelled S xs).map Prod.snd).toFinset=finiteTags I := by
  ext z
  have name : z∈((labelled S xs).map Prod.snd).toFinset ↔ ∃ x∈xs.map Prod.snd,atColumn S x=z := by
    simp only [labelled,List.map_map,Function.comp_def,List.mem_toFinset,List.mem_map];grind
  rw [name,finiteTags,Finset.mem_filter]
  constructor
  · rintro ⟨x,m,rfl⟩
    have iff_ := finite_member ok gp dis dir (z:=atColumn S x) rfl
    rw [fixed,other] at iff_
    exact ⟨iff_.mpr ((geo x).mp m),rfl⟩
  · rintro ⟨m,tag⟩
    have iff_ := finite_member ok gp dis dir tag
    rw [fixed,other] at iff_
    obtain ⟨a,b⟩ := iff_.mp m
    have eq : (z.point.1,roof (UpperChain S) z.point.1)=z.point := Prod.ext rfl (((graph_roof (upperChain_increasing S) z.point).mp a).2.symm)
    refine ⟨z.point.1,(geo _).mpr (by rw [eq];exact ⟨a,b⟩),?_⟩
    cases z; simpa [atColumn,finiteTag] using And.intro eq tag.symm

def fullDelta : Routine R F := .seq 5 Sweep.overlay
  (.seq 5 ((.seq (assign (.copy 38 36)) (assign (.copy 20 38)) : Code).code 5) both)

theorem replace_anchored {I J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points) (dis : exclusive J)
    (dir : Bool) {S T : Finset Point} (fixed : (J.side (!dir)).toFinset=S) (other : (J.side dir).toFinset=T)
    (xs ys : List Cell) (s : Mem) (a : Chain s.heap 1 xs) (b : Chain s.heap 1 ys)
    (l : xs.map Cell.point=UpperChain S) (r : ys.map Cell.point=UpperChain T)
    (curA : s.reg 22=head xs) (curB : s.reg 24=head ys) (start : s.reg 26=.nil) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    {archive : List Row} (prior : FiniteArchive s.heap I S archive) (saved : s.reg 38=Incidence.head archive) :
    ∃ (u t : Mem) (ps : List Proposal), fullDelta.Runs s t
      (Sweep.overlayCost (xs.length+ys.length)+90*(archive.length+(produced ps).length)+28) (s.size+xs.length+ys.length) ∧
      Queues u t S archive (produced ps) (finiteTags I \ finiteTags J) (finiteTags J \ finiteTags I) ∧
      FiniteArchive t.heap J S (produced ps) ∧ u.reg 0=s.reg 0 ∧ u.reg 3=s.reg 3 ∧ u.reg 5=.nil ∧ u.reg 19=.scalar 0 ∧
      ps.length≤xs.length+ys.length ∧ (∀ p∈s.heap.keys, ∀ f,read u.heap p f=read s.heap p f) ∧
      (∀ p∈ps,Sweep.SourcePair xs ys p) ∧ (∀ p∈ps,p.Stored t.heap) ∧ (∀ p∈ps,p.row∉s.heap.keys) := by
  have sorted : GeneralPosition (S∪T : Finset Point) := by rw [←fixed,←other,Finset.union_comm,side_union];exact gp
  have apart : Disjoint S T := by rw [←fixed,←other];cases dir <;> first | exact dis | exact dis.symm
  obtain ⟨m,ps,run,out,stream,order,distinct,geo,pairs,rows,apart_,frame,size,count,oldH,piv,rt,n,z⟩ :=
    Sweep.overlay_allocated sorted apart xs ys s a b l r curA curB start nil_ zero
  let u := (m.put 36 (m.reg 38)).put 38 (m.reg 20)
  have prep : (.seq (assign (.copy 38 36)) (assign (.copy 20 38)) : Code).exec m=some u := rfl
  have live (p) (member : p∈addresses archive) : p∈s.heap.keys := by
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,_,rd,_⟩ := prior.stream.column mem
    exact Finmap.mem_of_lookup_eq_some (fetch rd).choose_spec.1
  have old : FiniteArchive u.heap I S archive := {prior with stream:=prior.stream.frame (fun p m => frame p (live p m))}
  have now : FiniteArchive u.heap J S (produced ps) := ⟨stream,order.imp (fun x => x.le),distinct,finite_names ok gp dis dir fixed other geo⟩
  obtain ⟨t,queues⟩ := old.extract u now n z (oldH.trans saved) out
  have full := Routine.seq_runs 5 run (Routine.seq_runs 5 (Script.sound _ 5 prep).1 queues.run)
  refine ⟨u,t,ps,full.mono (by change _+1+(3+1+(_+23))≤_+_+28;omega) ?_,queues,
    {now with stream:=Stream.copy queues.frame now.stream},piv,rt,n,z,count,frame,pairs,?_,apart_⟩
  · change max (s.size+xs.length+ys.length) (max m.size m.size)≤_
    change m.size=s.size+ps.length at size
    omega
  · intro p pm
    let r := rows p pm
    refine ⟨(queues.frame _ 2 (by decide)).trans r.a,(queues.frame _ 3 (by decide)).trans r.b,
      (queues.frame _ 5 (by decide)).trans r.c,(queues.frame _ 6 (by decide)).trans r.d,?_⟩
    intro i
    obtain ⟨shell,row,lk,px,py⟩ := r.data i
    have atX : read t.heap (p.cells i).base 0=some (.scalar (p.cells i).point.1) :=
      (queues.frame _ _ (by decide)).trans (by change read m.heap _ _=_;simp [FingerTree.Code.read,lk,px])
    have atY : read t.heap (p.cells i).base 1=some (.scalar (p.cells i).point.2) :=
      (queues.frame _ _ (by decide)).trans (by change read m.heap _ _=_;simp [FingerTree.Code.read,lk,py])
    obtain ⟨rec,key,x'⟩ := fetch atX
    exact ⟨(queues.frame _ _ (by decide)).trans shell,rec,key,x',by simpa [FingerTree.Code.read,key] using atY⟩

theorem replace_finite {I J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points) (dis : exclusive J)
    (dir : Bool) {S T : Finset Point} (fixed : (J.side (!dir)).toFinset=S) (other : (J.side dir).toFinset=T)
    (xs ys : List Cell) (s : Mem) (a : Chain s.heap 1 xs) (b : Chain s.heap 1 ys)
    (l : xs.map Cell.point=UpperChain S) (r : ys.map Cell.point=UpperChain T)
    (curA : s.reg 22=head xs) (curB : s.reg 24=head ys) (start : s.reg 26=.nil) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    {archive : List Row} (prior : FiniteArchive s.heap I S archive) (saved : s.reg 38=Incidence.head archive) :
    ∃ (u t : Mem) (ps : List Proposal), fullDelta.Runs s t
      (Sweep.overlayCost (xs.length+ys.length)+90*(archive.length+(produced ps).length)+28) (s.size+xs.length+ys.length) ∧
      Queues u t S archive (produced ps) (finiteTags I \ finiteTags J) (finiteTags J \ finiteTags I) ∧
      FiniteArchive t.heap J S (produced ps) ∧ u.reg 0=s.reg 0 ∧ u.reg 3=s.reg 3 ∧ u.reg 5=.nil ∧ u.reg 19=.scalar 0 ∧
      ps.length≤xs.length+ys.length ∧ ∀ p∈s.heap.keys, ∀ f,read u.heap p f=read s.heap p f := by
  obtain ⟨u,t,ps,run,out,archive_,p,g,n,z,size,frame,_,_,_⟩ := replace_anchored ok gp dis dir fixed other xs ys s a b l r curA curB start nil_ zero prior saved
  exact ⟨u,t,ps,run,out,archive_,p,g,n,z,size,frame⟩

end DCH.Merger.Physical.BridgeCode.CertificateDifference
