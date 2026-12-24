module
public import DCH.Unified.Merger.TwoPhaseEngine.PendingSource
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {z : SiteData} {q : PayloadQuery j.state j.a j.d} {u v : State}

theorem Resident.move (res : Resident x sd base s z)
    (rows : ∀ i ∈ z.ids, t.heap.lookup i = s.heap.lookup i)
    (flags : saved t (arg 1) = saved s (arg 1) ∧ saved t (arg 4) = saved s (arg 4)) :
    Resident x sd base t z := by
  refine ⟨?_,?_,⟨flags.1.trans res.flags.1,flags.2.trans res.flags.2⟩,?_,
    res.visible,res.ends,res.orient⟩
  · intro i row lk
    apply Eq.trans _ (res.storage _ _ lk)
    rw [site_parts] at rows
    exact rows _ (List.mem_cons.mpr (.inr (List.mem_append_right _
      (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))))))
  · intro a b l r w hdr
    exact res.header _ _ _ _ _ ((rows _ (by simp [site_parts])).symm.trans hdr)
  intro a ma
  apply Eq.trans _ (res.lines _ ma)
  apply rows
  rcases ma with m|m
  · simp [site_parts,descriptors,show z.lo.line = some a from m]
  simp [site_parts,descriptors,show z.hi.line = some a from m]

def Siblings (x : Data) (sd : Bool) (f : Heap) (s : State) (js : List (Job S T H)) :=
  ∀ j ∈ js, Resident x sd f s j.z

open Fusion

theorem Siblings.pause {f : Heap} (all : Siblings x sd f s (j::js))
    (pre : Layout base s (j::js) done) {stop : PayloadPause q}
    (park : Parked x sd τ (Phase.ready s w) t j w z stop) :
    Siblings x sd f t js := by
  have keep := (pre.pause_kept park).2
  intro a ma
  apply (all a (.tail _ ma)).move
    (fun _ m => keep _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem ma,m⟩))
  rw [park.1]
  simp (disch := first | apply slots_ne; decide | decide) only [Function.update_of_ne,
    Fusion.reg_saved,Phase.ready,Store.put,and_self]

theorem Siblings.split {f : Heap} (all : Siblings x sd f s (j::js))
    (pre : Layout base s (j::js) done)
    (src : Source x sd τ s j w g n) (fork : Fork s t j w g n i l r)
    (reg : v.reg = t.reg) (land : Landed x (!sd) τ c t.heap l r v.heap)
    {a : SiteData} (west : Written v.heap l true a) (east : Written v.heap r false z)
    (go : swapTop.Runs v u 9 v.size) (head : u.reg (port 0) = .ptr r.site.addr)
    (bank : saved u = saved v) (hi : i < j.state.rows.size) :
    Siblings x sd f u js := by
  have keep := (pre.split_kept src fork reg land west east go head bank hi).2
  intro b mb
  apply (all b (.tail _ mb)).move
    (fun _ m => keep _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mb,m⟩))
  obtain ⟨_,pop,held,_⟩ := fork
  have same : saved v = saved t := by funext k;exact congrFun reg (slot k)
  rw [bank,same,held,pop]
  simp (disch := apply slots_ne;decide) only [reg_saved,Phase.ready,Store.put,Function.update_of_ne,
    and_self]

end DCH.Unified.Merger.TwoPhaseEngine.Refine
