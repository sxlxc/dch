module
public import DCH.Unified.Merger.TwoPhaseEngine.LiveJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open Fusion
variable {s t u v : State} {ext base g : Heap} {done : List SiteData} {y z : SiteData} {w : Word}
  {S T U : Finset Point} {H : Finset Shortcut} {j : Job S T H} {js : List (Job S T H)}
  {l r : ColumnRay.Shot} {i n k m fuel cost : ℕ} {c : PointCertificate S T H}
  {x : Data} {sd : Bool} {τ : Params} {L : List Point} {q : PayloadQuery j.state j.a j.d}

theorem LiveJobs.split (a : LiveJobs x sd τ ext base m U L s (j::js) done fuel)
    (src : Source x sd τ s j w g n)
    (run : popProbe.Runs s t (k+64) (j.cap s)) (fork : Fork s t j w g n i l r)
    (free : q.colors.Uncolored (i+1)) (fits : Fits j c i free.real.2)
    (reg : v.reg = t.reg) {p d : Scratch} (fire : rays.Runs (packed t p) (packed v d) cost t.size)
    (land : Landed x (!sd) τ c t.heap l r v.heap) (west : Written v.heap l true y)
    (east : Written v.heap r false z) (hi : y.hi.matches τ true (.selected c))
    (lo : z.lo.matches τ false (.selected c)) (go : swapTop.Runs v u 9 v.size)
    (head : u.reg (port 0) = .ptr r.site.addr) (bank : saved u = saved v)
    (resL : Resident x sd ext u y) (resR : Resident x sd ext u z) :
    let spent := openColumns L c.left.1 c.right.1
    spent ≤ fuel ∧ LiveJobs x sd τ ext base m U L u
      (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done (fuel-spent) := by
  obtain ⟨bound,active⟩ := a.1.split src (a.2.1.cap a.1.1) run fork free fits reg fire land
    west east hi lo go head bank
  have rest := a.2.2.split a.1.1 src fork reg land west east go head bank free.real.2
  refine ⟨bound,active,a.2.1.split src fork free fits west east,?_⟩
  intro b mb
  rcases List.mem_cons.mp mb with rfl|mb
  · exact resR
  rcases List.mem_cons.mp mb with rfl|mb
  · exact resL
  exact rest _ mb

end DCH.Unified.Merger.TwoPhaseEngine.Refine
