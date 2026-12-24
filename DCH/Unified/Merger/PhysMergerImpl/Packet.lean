module

public import DCH.Unified.Merger.PhysMergerImpl.Ports
public import DCH.Unified.Merger.MergerBands.PacketUpdate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Repair
open MergerBands SymbolicBridgeSearch PointerBridgeSearch
open MergerBands.Update (Edit Query Applied Contact)
open SymbolicApply (ApplyRegs applyLinearConst applyShortcutsRoutine applyShortcutsRoutine_sound)
open SymbolicCreate (CreateRegs)

open MergerBands.Update (Cache nextTable Shells names next_shells valid_next stable load)

def packetUpdate (side : Bool) (link : Fin 10) : Routine (16+Ports) 10 :=
  Banks.feed (MergerBands.Patch.splice side) (pointerUpdateRoutine link) 0 headPort

/-- The output of the packet loader is existential because its addresses
depend on the allocator. The subsequent premises refer to those addresses
only through the local post-apply heap. -/
theorem packetUpdate_runs {side : Bool} {left right : Option PerturbCmp.TaggedPoint} {L : List Point}
    {pool : Finset Point} {s : Mem} {a : Fin ApplyRegs → Word}
    {cache : Cache} {dir : Directory} {addrs : List ℕ}
    (base : DirStored10 dir s.heap pool) (sub : ∀ p ∈ L, p ∈ pool)
    (pkt : Packet10 dir s.heap (s.reg 0) L addrs)
    (lo : MergerBands.Patch.Anchor s.heap (s.reg 10) left) (hi : MergerBands.Patch.Anchor s.heap (s.reg 11) right)
    (ends : ∀ x ∈ left.toList ++ right.toList, x ∈ activePool pool)
    (cached : cache.Stored pool ⟨a,s.heap⟩ (MergerBands.Patch.window side left right L).length)
    {I : Inputs} {p : Point} (legal : I.Legal) (change : LegalReplace I side p L)
    {old new : Finset Point} (factor : ℕ)
    (keep : BridgeCode.PreservesSelections I (I.replace side p L) old new) :
    ∃ u ys, Update.Loaded side left right L pool s u a cache ys ∧
    let e := cache.edit ys
    let J := I.replace side p L
    let n := (I.report J).length
    ∀ {q : Query} {w : Renew.Window} {b : Fin PtrRegs → Word}
      {points marks c : Fin 16 → Word} {d : Fin CreateRegs → Word} {core frame : Rows 10},
      Ready q pool ⟨b,e.heap u.heap⟩ →
      Renew.Local points marks c d (e.heap u.heap) w (core ∪ frame) → w.InPool pool →
      ∀ {loc : LocatorTable} {root : ℕ} (report : Fin 16 → Word),
      report 9 = .ptr root → ∀ (link : Fin 10) (xs : List Cell),
      core.Disjoint frame → frame.keys ⊆ s.heap.keys → report 0 = head xs → Copy.Source core (.report link) xs →
      Based dir xs → J.points ⊆ pool →
      (∀ q ∈ I.visible, q ∈ J.visible →
        ∃ r, core.lookup (loc.locate q) = some r ∧ r 0 = .ptr (dir.base q)) →
      xs.map Cell.point = PerturbBridge.delta (PerturbBridge.hull I) (PerturbBridge.hull J) →
      ∃ (v : Store R 10) (r : SearchResult) (vtx mrk z : Mem) (t : Renew.Machine)
          (l k : Rows 10) (y : Mem) (out : Rows 10) (ads : List ℕ) (ticks : ℕ),
        let owned := l ∪ k ∪ core
        let next := nextTable I J loc xs
        let start := Banks.store s.reg (packed a b points marks c d report s.heap).reg s.heap
        let stop := Banks.store u.reg (Banks.store (Banks.store v.reg
          (Renew.args vtx.reg mrk.reg z.reg t.reg t.heap).reg t.heap).reg y.reg y.heap).reg y.heap
        (packetUpdate side link).Runs start stop ticks
          (s.size+L.length+2+4*w.size+2*n) ∧ Found e q u.heap v r ∧
        Renew.Installed t w (core ∪ frame) l k ∧
        (∀ᶠ x in levels, Applied e u.heap v.heap x ∧ Update.Contact q r x ∧ w.Sound x) ∧
        y.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧
        owned.Disjoint out ∧ out.Disjoint frame ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧
        y.reg 9 = .ptr root ∧ ReportPacket10 dir y.heap next (y.reg 0) (I.report J) ads ∧
        next.Valid J ∧ (∀ q ∈ I.visible, q ∈ J.visible → next.locate q = loc.locate q) ∧
        Shells dir owned next J ∧ SymbolicApply.PatchListRows owned (u.reg 0) ys ∧
        ticks + credit J new factor ≤ credit I old factor +
          (rate factor+120)*(1 + L.length + n + w.size + r.departures.length) := by
  obtain ⟨u,ys,ready⟩ := load base sub pkt lo hi ends cached
  refine ⟨u,ys,ready,?_⟩
  intro e J n q w b points marks c d core frame query tapes inside loc root report ptr link xs
    sep prior cur src based live survive order
  have same : xs.map Cell.point = I.report J :=
    order.trans (PerturbBridge.hull_report legal change)
  have named := names loc same
  have shells := next_shells src based same survive
  have valid := valid_next (d:=dir) (fun _ m _ n => base.2 (live m) (live n)) shells
  obtain ⟨v,r,vtx,mrk,z,t,l,k,y,out,ads,run,found,inst,sound,heap,df,do',ofr,keys,nd,root',packet,paid⟩ :=
    pointerUpdateRoutine_runs ready.edit query tapes inside legal change report ptr link xs
      sep cur src based named order factor ready.bound keep
  change (pointerUpdateRoutine link).Runs
    (packed (Function.update a SymbolicApply.applyPatchHeadReg (u.reg 0))
      b points marks c d report u.heap) _ (bill e r w n) (u.size+4*w.size+2*n) at run
  rw [← setHead] at run
  have go := Banks.feed_runs (b:=(packed a b points marks c d report s.heap).reg) 0 headPort ready.run run
  have le := ready.bound
  have sz := ready.run.output_size
  refine ⟨v,r,vtx,mrk,z,t,l,k,y,out,ads,_,go.mono le_rfl (by omega),found,inst,sound,
    heap,df,do',ofr,keys,nd,root',packet,valid,stable I J loc xs,?_,ready.survives tapes inst prior,?_⟩
  · intro q m
    obtain ⟨row,lk,field⟩ := shells q m
    exact ⟨row,under (rows_disjoint_union_right.mp inst.sep).1 lk,field⟩
  change bill e r w n + credit J new factor ≤ credit I old factor +
    rate factor * (1 + L.length + n + w.size + r.departures.length) at paid
  rw [Nat.add_mul]
  omega


end Repair

end DCH.Unified.Merger.PhysMergerImpl
