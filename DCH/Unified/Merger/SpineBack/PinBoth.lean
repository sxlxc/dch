module
public import DCH.Unified.Merger.SpineBack.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
variable {w : Window}

open Pin
def pinBoth := Banks.join walkPins walkPins 20
def Window.pinInputs (w : Window) := (Banks.store (w.pinArgs false) (w.pinArgs true) ∅).reg
def Window.bothCost (w : Window) := w.pinCost false + 1 + w.pinCost true

structure PinnedRows (x : Data) (tab : IncidentTable) (w : Window) (r : ℕ)
    (g h j : Heap) (τ : Params) (c : Columns) : Prop extends Pin.State x g j where
  header : j.lookup r = some (headerRow x)
  ends : CutEndpoints x j
  owners : Cross.Written x tab j
  kept : ∀ v ∈ x.all, v ∉ w.clipped false → v ∉ w.clipped true → j.lookup v.cache = h.lookup v.cache
  assign : Assigned x τ c h → Assigned x τ c j
  written : ∀ d, ∀ v ∈ w.clipped d, ∀ z ∈ w.band.mid,
    (v.eval τ).1 ∈ Set.Ico (c.lo z) (c.hi z) → v.side ≠ z.polarity → Extract.Pin j v (.ptr z.addr)

theorem bothRun (live : LiveGraph x r base g tab) (m : Cross.Model τ A I x c)
    (ok : Compare.Uniform x τ) (a : Ready x tab w I G r g h)
    {j} (pub : Published x tab r g h j) (sp : Split k j f) :
    ∃ y b, pinBoth.Runs ⟨w.pinInputs,k⟩ y w.bothCost k.keys.card ∧ Split y.heap b f ∧
      PinnedRows x tab w r g h b τ c := by
  have sv := survey live m.cert m.pad ok m.shape
  have chain : spine x = w.band.pre ++ (w.band.mid ++ w.band.post) := a.order.trans w.full.symm
  obtain ⟨t,mid,one,p,st,ep,left⟩ := walkRun live m sv _ (a.paths false) chain pub.toState
    pub.ends sp (w.cursor false k) le_rfl
  obtain ⟨y,b,two,q,res,ends,right⟩ := walkRun (s:=⟨w.pinArgs true,t.heap⟩) live m sv _ (a.paths true) chain st ep p
    (w.cursor true t.heap) le_rfl
  have sub (d) : w.clipped d ⊆ x.lane d :=
    fun _ n => (a.paths d).sub.subset (List.mem_append_left _ n)
  have keep (i) (off : i ∉ (w.clipped false).map Loc.cache)
      (ne : i ∉ (w.clipped true).map Loc.cache) :=
    (right.off i ne).trans (left.off i off)
  have away_ (i) (n : i ∉ x.all.map Loc.cache) : b.lookup i = j.lookup i :=
    keep i (fun hit => n (List.map_subset _ (fun _ m => inAll (sub false m)) hit))
      (fun hit => n (List.map_subset _ (fun _ m => inAll (sub true m)) hit))
  have diff {v : Loc} (mv : v ∈ x.all) (d) (n : v ∉ w.clipped d) :
      v.cache ∉ (w.clipped d).map Loc.cache := by
    intro hit
    obtain ⟨u,mu,e⟩ := List.mem_map.mp hit
    exact ((live.graph.separate (inAll (sub d mu)) mv).2 (fun eq => n (eq ▸ mu))).2 e
  refine ⟨_,_,(Banks.runs 20 one two).mono le_rfl (max_le le_rfl one.output_size),q,
    res,?_,ends,?_,?_,?_,?_⟩
  · rw [away_,pub.header]
    intro hit
    obtain ⟨_,mv,e⟩ := List.mem_map.mp hit
    exact (Pin.away live.graph mv).1 e
  · intro o mo
    rw [away_ _ (Cross.outside live.graph ⟨o,mo,rfl⟩).2.1]
    exact pub.owners o mo
  · intro v mv west east
    exact (keep _ (diff mv false west) (diff mv true east)).trans (pub.kept _ mv)
  · exact fun prior => right.assign (left.assign (prior.move pub.kept))
  intro d v mv z mz pos other
  have active := enabled_of_pin live.graph (m.cert.directions d) (sub d mv)
    ((a.paths d).pinnedVertex (m.cert.directions d) m.pad.legal mv)
  cases d
  · have ne : v ∉ w.clipped true := by
      intro hit
      have l := DisjointCoreFront.lane_side live.graph (sub false mv)
      have r := DisjointCoreFront.lane_side live.graph (sub true hit)
      exact Bool.false_ne_true (l.symm.trans r)
    unfold Extract.Pin
    rw [right.off _ (diff (inAll (sub false mv)) true ne)]
    exact left.made v mv active z mz pos other
  exact right.made v mv active z mz pos other

end DCH.Unified.Merger.SpineBack
