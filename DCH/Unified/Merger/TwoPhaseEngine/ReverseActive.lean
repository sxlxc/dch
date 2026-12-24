module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitPending
public import DCH.Unified.Merger.TwoPhaseEngine.BandFuel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay Overlay Fusion
open scoped Classical

namespace Refine
variable {s t u v : State} {base g : Heap} {done : List SiteData} {y z : SiteData} {w : Word}
  {S T U : Finset Point} {H : Finset Shortcut} {j : Job S T H} {js : List (Job S T H)}
  {l r : ColumnRay.Shot} {i n k limit fuel cost : ℕ} {c : PointCertificate S T H}
  {x : Data} {sd : Bool} {τ : Params} {L : List Point} {q : PayloadQuery j.state j.a j.d}

/-- The part of the reverse context paid for by the disjoint band intervals.
Cursor visits before reaching the bracket have a separate cost. -/
def Active (x : Data) (sd : Bool) (τ : Params) (base : Heap) (limit : ℕ)
    (U : Finset Point) (L : List Point) : Context S T H := fun s js done fuel =>
  Layout base s js done ∧ s.size ≤ limit ∧ Positive U js ∧ (∀ j ∈ js, Pending x sd τ j) ∧
    (js.map (allowance L)).sum ≤ fuel

theorem Active.pause {stop : PayloadPause q}
    (a : Active x sd τ base limit U L s (j::js) done fuel) (cap : j.cap s ≤ limit)
    (run : popProbe.Runs s t (k+64) (j.cap s))
    (parked : Parked x sd τ (Phase.ready s w) t j w y stop) :
    Active x sd τ base limit U L t js (y::done) fuel := by
  obtain ⟨pre,_,pos,pending,room⟩ := a
  obtain ⟨out,size,good⟩ := parked.preserve pre pos cap run
  simp only [List.map_cons,List.sum_cons] at room
  exact ⟨out,size,good,fun _ m => pending _ (.tail _ m),by omega⟩

theorem Active.split (a : Active x sd τ base limit U L s (j::js) done fuel)
    (src : Source x sd τ s j w g n) (cap : j.cap s ≤ limit)
    (run : popProbe.Runs s t (k+64) (j.cap s)) (fork : Fork s t j w g n i l r)
    (free : q.colors.Uncolored (i+1)) (fits : Fits j c i free.real.2)
    (reg : v.reg = t.reg) {p d : Scratch} (fire : rays.Runs (packed t p) (packed v d) cost t.size)
    (land : Landed x (!sd) τ c t.heap l r v.heap) (west : Written v.heap l true y)
    (east : Written v.heap r false z) (hi : y.hi.matches τ true (.selected c))
    (lo : z.lo.matches τ false (.selected c)) (go : swapTop.Runs v u 9 v.size)
    (head : u.reg (port 0) = .ptr r.site.addr) (bank : saved u = saved v) :
    let spent := openColumns L c.left.1 c.right.1
    spent ≤ fuel ∧ Active x sd τ base limit U L u
      (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done (fuel-spent) := by
  intro spent
  obtain ⟨pre,_,pos,pending,room⟩ := a
  have size : v.size ≤ t.size := fire.output_size
  have cells := pre.split src fork reg land west east go head bank free.real.2
  obtain ⟨e,w⟩ := (pending _ List.mem_cons_self).children fork free fits west east hi lo
  have bill := fits.columns y z L
  simp only [List.map_cons,List.sum_cons] at room
  refine ⟨by unfold spent;omega,cells,go.output_size.trans (size.trans (run.output_size.trans cap)),
    pos.split fits y z,?_,?_⟩
  · intro u m
    rcases List.mem_cons.mp m with rfl|m
    · exact e
    rcases List.mem_cons.mp m with rfl|m
    · exact w
    exact pending _ (.tail _ m)
  simp only [spent,List.map_cons,List.sum_cons]
  omega

end Refine

namespace Second
variable {S T : Finset Point} {H K : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S K tab)} {b : Bool} {τ : Params} {base f : Heap} {x : Data}
  {ys zs : List SiteData} {start v : State} {regs : Fin DisjointCoreWindow.R_win → Word}
  {raw : List (SiteBand S T H)} {limit : ℕ}

theorem Constructed.active {mode rel} (built : Constructed x b τ base zs blocks start regs v ys)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T) (slab : Repaired raw)
    (cuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (stack : CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse)
    (region : Region base f (zs.reverse.flatMap payloadRows ++ ys.reverse.flatMap descriptors))
    (size : v.size ≤ limit) :
    ∃ rest, Region rest f (zs.reverse.flatMap SiteData.ids) ∧
      ∀ L, Refine.Active x b τ rest limit (discretize S K) L v (jobs blocks ys) [] (bandVolume L raw) := by
  obtain ⟨rest,out,layout⟩ := built.layout region
  exact ⟨rest,out,fun L => ⟨layout,size,slab.positive cuts stack built.1.models,
    built.pending chain (slab.widths stack),band_allowance stack built.1.models L⟩⟩

end Second
end DCH.Unified.Merger.TwoPhaseEngine
