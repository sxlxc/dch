module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSelective
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Measured
import Mathlib.Tactic

/-! Recover the geometry of a measured refresh on the uncompressed overlay. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open SpineCore.Extract
variable {D : ℕ → Prop} {base outer logical actual : Heap} {tab : IncidentTable}

open SpineBack SpineCore.Init ArchivePath
variable {w : SpineBack.Window}

open GraphRows

theorem projected_geometry {τ : Params} {A : Inputs} {C : Columns}
    (live : LiveGraph x root base outer tab)
    (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    (mask : Packed D logical actual)
    (a : Geometry τ A x actual C) :
    Geometry τ A x logical C := by
  have off (i) (m : i ∈ area x) : logical.lookup i = actual.lookup i :=
    (mask.keep (off_area live.graph loc m)).symm
  have cache (v) (m : v ∈ x.all) : logical.lookup v.cache = actual.lookup v.cache :=
    off _ (show _ from
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))))
  have site (z) (m : z ∈ x.both) (i) (n : i ∈ z.ids) : logical.lookup i = actual.lookup i :=
    off _ (show _ from
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,n⟩)))
  refine ⟨a.order,a.bounds,?_,?_,?_⟩
  · intro d P v mv pin range forward
    rw [cache _ (inAll mv)]
    exact a.pins d P _ mv pin range forward
  · intro z m o mo
    rw [site z m o.addr (by simp [SiteData.ids,show z.owner = some o from mo])]
    exact a.owners _ m _ mo
  intro v m
  rw [cache _ m]
  exact a.assigned _ m

theorem measured_refresh (live : LiveGraph x root base outer tab)
    (logic : BareLogical x I K u)
    (a : Repair.Prepared x tab w I K root outer h)
    (sp : Split g a.actual f) (start : Selective.Starts x w I K) (local_ : Selective.Local x w I K) :
    ∃ n t j full, Selective.Visible.refresh.Runs ⟨Selective.args w,g⟩ t n g.keys.card ∧
      Split t.heap j f ∧ SpineOverlay x outer full ∧ full.lookup root = some (headerRow x) ∧
      Packed a.masks full j ∧ ∀ᶠ τ in levels,
        Geometry τ (painted τ I K) x full (Axis.columns τ (painted τ I K) x) ∧
        n ≤ Selective.Visible.charge x w (painted τ I K) τ := by
  obtain ⟨physical,old⟩ := Packed.exists_heap a.masks outer
  have inside := interior a.locs a.shelter
  obtain ⟨view,tags⟩ := projectedGraph live (fun i m => deep_of_interior (inside i m)) inside old
  have entry := packed_incoming live a.incoming a.locs old a.packing a.clear
  have clear (i) (no : ¬a.masks i) (mem : i ∈ x.all.map Loc.addr) : ¬scalarTag physical i := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mem
    exact mt (tags v mv).mp no
  obtain ⟨n,t,j,run,split,ov,header,_,geo⟩ := Selective.Visible.measured_runs view logic entry sp start local_
    (fun d v m => clear _ (a.cuts d v m)
      (List.mem_map_of_mem (inAll (b:=d) (by rw [a.incoming.normalized.lanes]; simp [Slice.full,m]) : v ∈ x.all)))
      (fun d i eq => clear _ (a.limits d i eq)) (fun z m kind => clear _ (a.reset z m kind))
  obtain ⟨full,out,mask⟩ := restore_overlay live view ov a.locs old
  refine ⟨n,t,j,full,run,split,out,?_,mask,
    geo.mono fun _ a₀ => ⟨projected_geometry live a.locs mask a₀.1,a₀.2⟩⟩
  rw [←header]
  refine (mask.keep ?_).symm
  intro m
  exact (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (a.locs _ m)))))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
