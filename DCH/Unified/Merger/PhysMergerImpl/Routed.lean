module

public import DCH.Unified.Merger.PhysMergerImpl.Isolate
public import DCH.Unified.Merger.PhysMergerImpl.Cursor
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


open MergerInit (source)

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {owned frame : Rows 10} {side : Bool} {p : Point} {L : List Point}

def routed (side : Bool) : CertRefine.Program :=
  .seq 8 (seek side) (replaceChain side)

/-- The cursor walk uses horizontal coordinate equality after skipping
both guards. It incurs an explicit prefix-length charge. -/
theorem routed_runs {s : Mem} {ads : List ℕ}
    (rep : PhysRep d dir I loc phi owned) (edit : LegalReplace I side p L)
    (heap : s.heap = owned ∪ frame) (df : owned.Disjoint frame)
    (cur : s.reg 0 = .ptr (loc.locate p)) (top : s.reg 9 = .ptr dir)
    (base : DirStored10 d frame (I.points ∪ L.toFinset)) (pkt : Packet10 d frame (s.reg 1) L ads) :
    ∃ t g rest xs victim, (routed side).Runs s t
        (5*(I.side side).length+25*L.length+51) (s.size+L.length) ∧
        t.heap = g ∪ rest ∪ frame ∧ (g ∪ rest).Disjoint frame ∧ g.Disjoint rest ∧
        t.reg 9 = .ptr dir ∧ victim ∈ owned ∧ victim ∉ t.heap ∧
        Bypass.Paired g (source (I.replace side p L) side) xs ∧
        Rest d dir I loc phi side xs rest ∧ Resident d dir I loc phi rest ∧
        (g ∪ rest).keys.card + 1 = owned.keys.card + L.length := by
  obtain ⟨h,g,xs,rfl,sep,chain,rest⟩ := focus rep side
  obtain ⟨us,vs,before,after,old,new,pre⟩ := source_split rep.legal edit
  have inside : us.length < xs.length := by rw [chain.len,old];simp
  obtain ⟨ls,v,rs,rfl,left⟩ := split_address inside
  have hit : v ∈ h := by rw [← Finmap.mem_keys,chain.keys];simp
  obtain ⟨u,find,hu,ptr',pack,root⟩ :=
    cursor_runs rep sep chain rest left old pre heap df top cur edit.exposed base
      (Finset.mem_union_left _ (Tie.visible_point edit.exposed))
  have total : us.length ≤ (I.side side).length+4 := by
    have size : (source I side).length = (I.side side).length+4 := by
      cases side <;> simp [source,PerturbBridge.east,PerturbBridge.west,PerturbBridge.wrap,Inputs.side]
    rw [old,List.length_append] at size
    omega
  have sz := find.output_size
  rw [rows_union_assoc] at heap
  obtain ⟨hf,gf⟩ := rows_disjoint_union_left.mp df
  obtain ⟨t,k,bs,run,ptr,out,dis,free,live,len,_⟩ :=
    replaceChain_runs before after old new chain left (hu.trans heap)
      (rows_disjoint_union_right.mpr ⟨sep,hf⟩) ptr' (extendDir gf base) (extendPacket gf (pack.symm ▸ pkt))
  obtain ⟨kg,kf⟩ := rows_disjoint_union_right.mp dis
  refine ⟨t,k,g,_,v,(Routine.seq_runs 8 find run).mono (by omega) (by omega),out.trans (rows_union_assoc ..).symm,
    rows_disjoint_union_left.mpr ⟨kf,gf⟩,kg,ptr.trans (root.trans top),Finmap.mem_union.mpr (.inl hit),free,live,rest.same ?_,rest.resident rep sep chain,?_⟩
  · cases ls with
    | nil => simp at left;omega
    | cons => rfl
  rw [rows_union_card kg,rows_union_card sep,live.card,chain.card,old,new]
  simp only [List.length_append,List.length_cons,List.length_map]
  omega

end Link

end DCH.Unified.Merger.PhysMergerImpl
