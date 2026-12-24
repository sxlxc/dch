module

public import DCH.Unified.Merger.MergerBands.Certified
public import DCH.Unified.Merger.MergerBands.Closure
public import DCH.Unified.Merger.MergerBands.PacketUpdate
import Mathlib.Tactic

/-! Physical merger sweeps for the ten-field machine.

* `initSourcesRoutine` starts with the public packets. Its header has the
  core and both padded source chains.
* `Init.pair` consumes linked gate and selection records. It creates both
  shortcut families and frees all temporary lists. The record producer is
  a separate obligation between these two routines.
* `Init.attach` publishes list heads. `reclaimBandsRoutine` uses these
  heads to dispose of the complete layout.
* `packetUpdate` loads the local patch including its two optional anchors,
  then runs `symbolicUpdateStepRoutine`. The search chains, renewal records
  and linked report source must be available in the post-apply heap.
-/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Init
open PerturbBridge Renew

/-- Linear bound for both physical directional sweeps, including scratch
space. The only geometric correspondence needed for the records is on
their gate and ray-exit columns. -/
theorem families_runs {I : Inputs} {h : Rows 10} {p q : Ports}
    {bs cs : List Gaps.Band} (legal : I.Legal)
    (a : Input p h I.points (east I) bs) (b : Input q h I.points (west I) cs)
    (records : ∀ᶠ t in levels, let J := evaluated t I
      Matches t J.left J.right bs ∧ Matches t J.right J.left cs) :
    let n := 1+I.left.length+I.right.length
    ∃ (x y z x' y' z' : Mem) (t u : Machine) (l r : Rows 10),
      pair.Runs (Banks.store (p.regs h) (q.regs h) h)
        (Banks.store (stop x y z t) (stop x' y' z' u) u.heap)
        ((82*localRate+9)*n) (h.keys.card+320*n) ∧
      Installed t (batch (east I) bs) h ∅ l ∧ Installed u (batch (west I) cs) t.heap ∅ r ∧
      u.heap = r ∪ l ∪ h ∧ r.Disjoint l ∧ (r ∪ l).Disjoint h ∧
      (r ∪ l).keys.card ≤ 80*n ∧ Seed.Contains t.heap u.heap ∧
      (∀ᶠ t in levels, Realization I bs cs t) := by
  obtain ⟨x,y,z,x',y',z',t,u,l,r,run,one,two,heap,sep,away,size,inc,good⟩ := pair_runs a b
  obtain ⟨geometry,bound⟩ := realize_pair legal records good
  refine ⟨x,y,z,x',y',z',t,u,l,r,run.mono ?_ (by omega),one,two,heap,sep,away,
    size.trans bound,inc,geometry⟩
  rw [Nat.add_mul (82*localRate) 9,Nat.mul_right_comm 82]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

end Init

/-- The source initializer and disposer use the same public root port.
Disposal returns exactly the report allocation and the input frame. -/
theorem source_roundtrip (d : Directory) (I : Inputs) (s : Init.State) (frame : Rows 10)
    (aa bb : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (dir : DirStored10 d frame I.points) (left : Packet10 d frame (s.reg 0) I.left aa)
    (right : Packet10 d frame (s.reg 1) I.right bb) :
    let n := 1+I.left.length+I.right.length
    ∃ t u owned out root loc work free ads,
      initSourcesRoutine.Runs s t work (450*n+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧ out.Disjoint frame ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg 9 = .ptr root ∧ Sources d root I loc owned ∧
      ReportPacket10 d t.heap loc (t.reg 0) I.visible ads ∧
      (reclaimBandsRoutine.bank 32).Runs t u free t.size ∧ u.heap = out ∪ frame ∧
      work + free ≤ 1154*n := by
  obtain ⟨t,owned,out,root,loc,work,ads,run,eq,df,ofr,do',keys,nd,ptr,src,layout,pkt,cost⟩ :=
    initSourcesRoutine_runs d I s frame aa bb legal heap dir left right
  obtain ⟨u,k,go,last,bound⟩ := reclaimBandsRoutine_runs (t.base (R:=16) (K:=32)) layout
    (eq.trans (rows_union_assoc ..)) (rows_disjoint_union_right.mpr ⟨do',df⟩) ptr
  have reclaim := reclaimBandsRoutine.bank_runs (t.extra (R:=16) (K:=32)) go
  rw [Store.extend_base] at reclaim
  rw [src.live_space] at bound
  exact ⟨t,_,owned,out,root,loc,work,k,ads,run,eq,ofr,keys,nd,ptr,src,pkt,reclaim,last,by omega⟩

end DCH.Unified.Merger.MergerBands
