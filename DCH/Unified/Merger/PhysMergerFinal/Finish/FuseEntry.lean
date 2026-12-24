module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseEndRows
import Mathlib.Tactic

/-! The actual site headers and their two boundary probes survive relabeling. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore SpineCore.Init Overlay
variable {J : Inputs} {G : Finset Point} {name : TieBookWrapper.Name} {tab : IncidentTable}
  {outer : Heap} {zz : SiteData}

variable {src : Data} {z y : SiteData} {e : BoundRec}
  {pre_ post_ : List SiteData} {job : Job}

namespace Supplied

theorem pair (a : Supplied J G name root x h) (lab : Relabeled src x)
    (mask : Compressed x h g) (site : OnSpine src job) :
    EndRows x (!job.lane) g (Incident.bound lab.tags job.west) ∧
    EndRows x (!job.lane) g (Incident.bound lab.tags job.east) := by
  have ends {z : SiteData} (m : z ∈ spine src) :
      EndRows x z.polarity g (Incident.bound lab.tags z.lo) ∧
      EndRows x z.polarity g (Incident.bound lab.tags z.hi) := by
    have nz : Incident.site lab.tags z ∈ spine x := lab.spine.symm ▸ List.mem_map_of_mem m
    exact ⟨a.endRows (z:=Incident.site lab.tags z) mask nz List.mem_cons_self,a.endRows (z:=Incident.site lab.tags z) mask nz (.tail _ List.mem_cons_self)⟩
  rcases site with ⟨z,m,rfl⟩|⟨ps,z,y,qs,eq,_,pol,rfl⟩
  · simp only [Fuse.inside,Bool.not_not]
    exact ends m
  simp only [across,Bool.not_not]
  exact ⟨(ends (z:=z) (by simp [eq])).2,pol ▸ (ends (z:=y) (by simp [eq])).1⟩

theorem entry (a : Supplied J G name root x h) (mask : Compressed x h g)
    (seq : spine x = pre_ ++ z::post_) :
    Machine.Header g z (optPtr (post_.head?.map SiteData.addr)) := by
  have mz : z ∈ spine x := by simp [seq]
  have m := (a.plain mz).1
  have lo := a.endRows mask mz List.mem_cons_self
  have hi := a.endRows mask mz (.tail _ List.mem_cons_self)
  obtain ⟨base,outer,tab,live,ov⟩ := a.graph
  constructor
  · obtain ⟨row,lk,_,nxt⟩ := ov.links _ _ _ seq
    obtain ⟨i,hj,same⟩ := List.mem_iff_getElem.mp m
    have st := (live.graph.resident _).rows _ hj
    simp only [same] at st
    have site := st.1
    rw [same] at site
    obtain ⟨q,rd,get⟩ := read live ov mask m (by simp [SiteData.ids]) site
    cases Option.some.inj (rd.symm.trans (mask.read lk))
    exact ⟨_,mask.read lk,get 2 (by decide),get 3 (by decide),(compress_other (by decide)).trans nxt⟩
  · obtain ⟨_,rd,get⟩ := lo.bound
    exact ⟨_,rd,get 1 (by decide),get 4 (by decide)⟩
  · obtain ⟨_,rd,get⟩ := hi.bound
    exact ⟨_,rd,get 0 (by decide),get 1 (by decide)⟩
  apply Seek.packed_slot mask (by decide)
  obtain ⟨_,lt,same⟩ := List.mem_iff_getElem.mp lo.vertex
  obtain ⟨_,_,⟨_,lk,_,_,_,_,bit,_⟩,_⟩ := (a.lanes z.polarity).cells _ lt
  rw [same] at lk
  exact ⟨_,lk,bit⟩

theorem header (a : Supplied J G name root x h) (lab : Relabeled src x)
    (mask : Compressed x h g) (seq : spine src = pre_ ++ z::post_) :
    Machine.Header g z (optPtr (post_.head?.map SiteData.addr)) := by
  have eq := lab.spine
  rw [seq,List.map_append,List.map_cons] at eq
  have res := a.entry mask eq
  cases post_ <;> exact ⟨res.site,res.lo,res.hi,res.side⟩

end Supplied

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
