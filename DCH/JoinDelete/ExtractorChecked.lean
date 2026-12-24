module

public import DCH.JoinDelete.ExtractorSite
import Mathlib.Tactic

/-! Complete checked deletion at a proper extractor fork. Both outcomes
of the native density comparison use the same program, and the potential
bound follows the branch and the recursive child calls actually executed. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open ExtractorMove (Mem)
open scoped Classical

/-- The global forest opens the two child headers of the cleaned proper
fork. When relocation is needed it exposes the smaller-child representation
and folds the successfully rebuilt layout back into the forest. The caller
receives the exact fresh packet footprint relative to the pre-copy heap. -/
def OpenCheck (Q : Routine 16 9) (step : PhysicalStep σ) (live : Point→Bool) (d : Directory) (send : Bool)
    (ops : Operations σ) (resident : Storage→ℕ→σ→Inputs→LocatorTable→Prop)
    (forest : Storage→TraversalState σ→Prop) (root limit : ℕ) (pivot : Cell) (before : Finset Point) :=
  ∀ (m : Mem) (a : TraversalState σ) (X : List Point) (cache : σ) (loc : LocatorTable),
    let s : TraversalState σ := ⟨.fork a.tree (.leaf X) cache loc,a.mergerTime,a.mergerUnits⟩
    let ps := newlyVisible before s.store
    forest m.heap s → m.size≤limit → m.reg 12=.ptr root → m.reg 2=.ptr pivot.addr → Detached d m.heap pivot.point pivot.addr →
    (∃ h,forest h s ∧ Extends h m.heap ∧ (send=true → PacketCopy.FreshPacket d h m.heap ps (m.reg 0))) →
    ∃ child owner,(FingerTree.Code.read m.heap root 2=some (.scalar (UpperChain s.store).length) →
      Counts m.heap root child owner a.store X.toFinset) ∧
      (needsExtraction a.store X.toFinset → ∃ site : RebuildSite Q step live d send m a X root child owner pivot ps limit,
        ∀ h z,Rebuilt resident ops d site.rep a X root owner site.outer h z → forest h z)

theorem gate_at_site {σ Q} {step : PhysicalStep σ} {f live d send} {ops : Operations σ} {resident forest root limit pivot before}
    (meaning : CreateRefinement ops resident) (opened : OpenCheck Q step live d send ops resident forest root limit pivot before)
    (m : Mem) (s : TraversalState σ) (state : forest m.heap s) (size : m.size≤limit) (atRoot : m.reg 12=.ptr root)
    (slot : m.reg 2=.ptr pivot.addr) (detached : Detached d m.heap pivot.point pivot.addr)
    (counter : FingerTree.Code.read m.heap root 2=some (.scalar (UpperChain s.store).length))
    (packet : send=true → Packet d m.heap (newlyVisible before s.store) (m.reg 0))
    (fresh : ∃ h,forest h s ∧ Extends h m.heap ∧ (send=true → PacketCopy.FreshPacket d h m.heap (newlyVisible before s.store) (m.reg 0)))
    {logical} (valid : s.tree.Valid logical) (fit : (Form.branch true f .leaf).Fits false s.tree) (absent : pivot.point∉s.store) :
    ∃ n z,(gate (active Q)).Runs m n (clock z-clock s+20) limit ∧ clock s≤clock z ∧
      CheckRun ops (.branch true f .leaf) step s z ∧ forest n.heap z ∧
      (send=true → Packet d n.heap (newlyVisible before s.store) (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧
      Detached d n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr root := by
  obtain ⟨tree,time,units⟩ := s
  cases tree with
  | leaf => contradiction
  | fork l r cm tab =>
    cases r with
    | fork => obtain ⟨_,bad,_⟩ := fit;contradiction
    | leaf X =>
      let a : TraversalState σ := ⟨l,time,units⟩
      obtain ⟨child,owner,counts,positive⟩ := opened m a X cm tab state size atRoot slot detached fresh
      by_cases need : needsExtraction a.store X.toFinset
      · obtain ⟨site,close⟩ := positive need
        obtain ⟨n,z,go,mon,check,new_,report,old,held,where_⟩ := site.run meaning cm tab f atRoot size
          (counts counter) valid.2.2.1 (fit.2.2 rfl).2.2.1 need absent
        exact ⟨n,z,go.mono (Nat.le_add_right ..) le_rfl,mon,check,close _ _ new_,report,old,held,where_⟩
      · have go := keep_runs (active Q) m atRoot (counts counter) need
        refine ⟨_,_,go.mono (by simp) size,le_rfl,.keep need,state,packet,?_,detached,?_⟩ <;>
          simpa [loaded,Store.put,Function.update] using (by first | exact slot | exact atRoot)

private theorem after_settle {σ f logical φ C live} {s z : TraversalState σ} {S p}
    (del : Removal live S s.store p) (end_ : Settled f logical φ C live s z) :
    Removal live S z.store p ∧ newlyVisible S z.store=newlyVisible S s.store := by
  refine ⟨⟨end_.sub.trans del.subset,fun hit => del.absent (end_.sub hit),?_⟩,by simp only [newlyVisible,end_.chain]⟩
  intro q old ne why
  obtain alive|visible := why
  · exact end_.keep _ (del.preserve q old ne (.inl alive)) alive
  · have still := visible_in_child del.subset (del.preserve q old ne (.inr visible)) visible
    exact upperVertices_subset _ (mem_upperChain.mp (end_.chain ▸ mem_upperChain.mpr (mem_vertexFinset.mp still)))

/-- All same-level raw tombstone cleanups use the actual compiled resume
program. The subsequent gate calls the strict child supplied by the proper
extractor site and preserves the public report across either branch. -/
theorem checked_paid {σ Q M R} {ops : Operations σ} {d live resident cap logical φ C}
    (spec : Spec ops logical φ C) (native : Replace M ops d resident cap) (create_ : CreateRefinement ops resident)
    (send : Bool) (l : Form) {m side c sibling time units cache loc v node childNode below dir pre post tag}
    (site : Site Q (Paid ops live l logical φ C) (Paid ops live .leaf logical φ C) d live resident cap m
      side c sibling time units cache loc v node childNode below dir pre post tag)
    (forest : Storage→TraversalState σ→Prop)
    (reopen : ∀ b k,Replaced resident d side sibling dir node pre post v ⟨forkAt side c sibling cache loc,time,units⟩ b k →
      forest (setField (setField k node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ h k b,Extends h k → forest h b → forest k b)
    (opened : OpenSites Q (Paid ops live l logical φ C) (Paid ops live .leaf logical φ C) d live resident forest cap node pre post v)
    (gateSite : OpenCheck R (Paid ops live l logical φ C) live d send ops resident forest node cap v (c.store∪sibling.store))
    (room : send=true → ∀ (k : Mem) b,forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤cap)
    (meaning : ∀ h b,forest h b → b.tree.Valid logical ∧ (Form.branch true l .leaf).Fits false b.tree)
    (valid : (forkAt side c sibling cache loc).Valid logical)
    (fit : (Form.branch true l .leaf).Fits false (forkAt side c sibling cache loc)) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ n z,(checked send Q M (active R)).Runs m n (clock z-clock a) cap ∧ clock a≤clock z ∧
      Paid ops live (.branch true l .leaf) logical φ C a v.point z (newlyVisible a.store z.store) ∧
      (send=true → Packet d n.heap (newlyVisible a.store z.store) (n.reg 0)) ∧ n.reg 2=.ptr v.addr ∧
      Detached d n.heap v.point v.addr ∧ forest n.heap z ∧ n.reg 12=.ptr node := by
  dsimp only
  let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
  have source : a.store=c.store∪sibling.store := forkAt_store ..
  let cert := RawFinished (.branch true l .leaf) logical φ C live
  have raw := (resume_raw native opened).withCertificate (cert:=cert) (fun _ _ _ _ _ old new_ hit path =>
    raw_finished spec (meaning _ _ old.1).1 (meaning _ _ old.1).2 hit (meaning _ _ new_.1).1 path rfl)
  let packetCap := fun b : TraversalState σ => if send then cap else cap+(newlyVisible (c.store∪sibling.store) b.store).length
  have space (k : Mem) (b) (ok : forest k.heap b) (active : Active d node pre post v k.heap b) (bound : k.size≤cap) :
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤packetCap b := by
    cases send with
    | false => exact Nat.add_le_add_right bound _
    | true => exact room rfl _ _ ok active bound
  obtain ⟨k,b,go,mon,_,removed,alive,packet,ret,current,held,root,counter,reserve,fresh,
    t,visits,deaths,created,⟨h,atT⟩,first,trace⟩ :=
    checked_mode_history send native site forest reopen extend_ cert raw l .leaf packetCap space
  have size : k.size≤cap := by have bound := go.output_size;cases send <;> simpa [packetCap] using bound
  have props := meaning k.heap b current
  obtain ⟨n,z,gate_,later,check,post,reply,slot,pivot,root_⟩ := gate_at_site create_ gateSite k b current size root ret held counter
    (source ▸ packet) (source ▸ fresh) props.1 props.2 removed.absent
  have settled := proper_settled spec check props.1 props.2 (meaning _ _ post).1
  obtain ⟨del,report⟩ := after_settle removed settled
  have hit : v.point∈UpperChain a.store := by simp [a,TraversalState.store,forkAt_store,site.order]
  have initial := raw_finished spec valid fit hit (meaning h t atT).1 first rfl
  have usage := trace.flush_units (removalUnits (.branch true l .leaf)) (fun _ _ _ _ x => x.2.energy)
  simp only [List.length_reverse,List.length_nil,Nat.cast_zero,sub_zero] at usage
  have startCost := initial.energy
  have sub := flush_budget trace (fun _ _ _ _ x => x.2.budget)
  have whole := Routine.seq_runs 0 go gate_
  have logicalRun : CheckedRun.atForm ops live (.branch true l .leaf) a v.point z (newlyVisible a.store b.store) :=
    .finish (project_paid_path first) (trace.mapStep (fun _ _ _ _ one => project_paid_path one.1)) (project_check check)
  refine ⟨n,z,whole.mono ?_ ?_,mon.trans later,⟨report ▸ logicalRun,settled.valid,settled.fits,⟨hit,del,report ▸ alive⟩,rfl,
    (initial.budget.trans sub).trans settled.budget,?_⟩,?_,slot,pivot,post,root_⟩
  · omega
  · cases send <;> simp [packetCap]
  · have settledEnergy := settled.energy
    change z.fullEnergy live+(newlyVisible a.store z.store).length+removalUnits (.branch true l .leaf)≤a.fullEnergy live
    rw [report]
    change b.fullEnergy live+(newlyVisible a.store b.store).length+_≤_ at usage
    dsimp only [a] at *
    omega
  · intro yes
    change Packet d n.heap (newlyVisible a.store z.store) (n.reg 0)
    rw [report,source];exact reply yes

end DCH.JoinDelete.Physical.ExtractorGate
