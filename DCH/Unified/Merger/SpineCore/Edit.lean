module
public import DCH.Unified.Merger.SpineCore.Extract
public import DCH.Unified.Merger.SpineCore.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

open Overlay Historical PhysMergerStep
open DCH.JoinDelete.Physical (Directory)

def readAnchorsRoutine := readAnchors.toRoutine 0

def ReadablePacket (x : Data) (h : Heap) (lo pivot hi : Loc) (addr : ℕ) :=
  ∀ (s : State) (f : Heap), Split s.heap h f → s.reg 2 = .ptr addr →
    ∃ t, readAnchorsRoutine.Runs s t 128 s.size ∧ t.heap = s.heap ∧ t.reg 31 = s.reg 31 ∧
      Packet x h lo pivot hi t

def ids (rows : List (Bool × SiteData)) := (rows.map Prod.snd).map SiteData.addr

def NoStale (x : Data) (xs : List ℕ) (pivot : Loc) :=
  ∀ d, ∀ z ∈ x.archive d, z.owner = none → z.addr ∈ outside (archives x) xs d →
    z.lo.vertex ≠ pivot ∧ z.hi.vertex ≠ pivot ∧ pivot ∉ z.inner

theorem no_stale {x : Data} {rows : List (Bool × SiteData)} {pivot : Loc}
    (safe : clean x rows pivot) : NoStale x (ids rows) pivot := by
  intro d z m plain ext
  exact safe d z m plain fun n => ((exterior ..).mp ext).2 (List.mem_map_of_mem n)

structure Extraction (x : Data) (root : ℕ) (h : Heap) (rows : List (Bool × SiteData))
    (l r : List ℕ) (pivot : Loc) : Prop where
  interval : addresses x = l ++ (ids rows ++ r)
  clean : NoStale x (ids rows) pivot
  runs : ∀ (s : State) (f : Heap), Split s.heap h f → s.reg 31 = .ptr root →
    s.reg 5 = front (ids rows ++ r) → s.reg 6 = front r →
    ∃ t k, extractSlabRoutine.Runs s t 4096 s.size ∧ Split t.heap k f ∧
      Unlinked x root h k l (ids rows) r ∧ Saved t h root l (ids rows) r

variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {h : Heap} {b flip : Bool} {p : Point} {xs : List Point}

/-- The split and all machine outputs refer to the same certified historical rows.
The caller provides the first address and the exclusive stop address. -/
theorem extraction_of_edit (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ x g a lo hi, SpineOverlay x g h ∧ Logical x I K u ∧ DisjointCoreFront.Neighbors x b a lo hi ∧
      a.pivot.addr = u p ∧ ∀ᶠ τ in levels,
      ∃ view : SpliceView, view.old = TieBookWrapper.winner τ I K p ∧
        view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
        ∃ (w : History.GuardAt τ I J K G b x a lo hi view) (c : Columns),
          Geometry τ (painted τ I K) x h c ∧
          Nonempty (FringeInput w.faces.part w.pair.back view (lo.eval τ) (hi.eval τ)
            ((painted τ J G).side b).toFinset) ∧
          ReadablePacket x h lo a.pivot hi (u p) ∧
          ∃ rows l r, Slab x b c w rows ∧ Extraction x root h rows l r a.pivot := by
  obtain ⟨x,g,a,lo,hi,⟨base,tab,live⟩,hdr,ov,logic,near,loc,guard⟩ := slab_of_edit rep edit
  refine ⟨x,g,a,lo,hi,ov,logic,near,loc,?_⟩
  filter_upwards [guard] with τ win
  obtain ⟨view,old,fresh,w,c,geo,fr,rows,slab,safe⟩ := win
  obtain ⟨pre,post,cut⟩ := slab.contiguous
  have eq : addresses x = pre.map SiteData.addr ++ (ids rows ++ post.map SiteData.addr) := by
    simp only [addresses,cut,List.map_append,ids]
  refine ⟨view,old,fresh,w,c,geo,fr,?_,rows,_,_,slab,eq,no_stale safe,?_⟩
  · intro s f sp ptr
    rw [←loc] at ptr
    obtain ⟨t,ev,heap,rootEq,pkt⟩ := readAnchors_exec live ov geo near sp ptr
    have run := (Step.sound _ 0 ev).1
    rw [show readAnchors.allocs = 0 by decide,Nat.add_zero] at run
    exact ⟨t,run.mono (by decide) le_rfl,heap,rootEq,pkt⟩
  intro s f split rootPtr cur stop
  exact extractSlab_runs (prepare live ov geo.order hdr) eq (by simpa [ids] using slab.size.1)
    (by simpa [ids] using slab.size.2) split rootPtr cur stop


end Extract

end DCH.Unified.Merger.SpineCore
