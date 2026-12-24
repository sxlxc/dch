module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Shot
public import DCH.Unified.Merger.TwoPhaseEngine.ChildResident
public import DCH.Unified.Merger.TwoPhaseEngine.LiveSplit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open TwoPhaseEngine Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay Fusion CertRefine
open scoped Classical

variable {s t u v : State} {base g f ext : Heap} {limit : ℕ} {y z : SiteData} {w : Word}
  {S T U : Finset Point} {H : Finset Shortcut} {j : Job S T H} {js : List (Job S T H)}
  {done : List SiteData} {l r : ColumnRay.Shot} {i n k m cost fuel : ℕ} {x : Data}
  {sd : Bool} {τ : Params} {c : PointCertificate S T H} {L : List Point}
  {q : PayloadQuery j.state j.a j.d} {p d : Scratch}

private theorem active_split (a : Active x sd τ base limit U L s (j::js) done fuel)
    (src : Source x sd τ s j w g n) (cap : j.cap s ≤ limit)
    (run : popProbe.Runs s t (k+64) (j.cap s)) (fork : Fork s t j w g n i l r)
    (free : q.colors.Uncolored (i+1)) (fits : Fits j c i free.real.2)
    (reg : v.reg = t.reg) (size : v.size ≤ t.size)
    (land : Landed x (!sd) τ c t.heap l r v.heap) (west : Written v.heap l true y)
    (east : Written v.heap r false z) (hi : y.hi.matches τ true (.selected c))
    (lo : z.lo.matches τ false (.selected c)) (go : swapTop.Runs v u 9 v.size)
    (head : u.reg (port 0) = .ptr r.site.addr) (bank : saved u = saved v) :
    let spent := openColumns L c.left.1 c.right.1
    spent ≤ fuel ∧ Active x sd τ base limit U L u
      (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done (fuel-spent) := by
  intro spent
  obtain ⟨pre,_,pos,pending,room⟩ := a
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

theorem live_split (a : LiveJobs x sd τ ext base m U L s (j::js) done fuel)
    (src : Source x sd τ s j w g n)
    (run : popProbe.Runs s t (k+64) (j.cap s)) (fork : Fork s t j w g n i l r)
    (free : q.colors.Uncolored (i+1)) (fits : Fits j c i free.real.2)
    (reg : v.reg = t.reg) (size : v.size ≤ t.size)
    (land : Landed x (!sd) τ c t.heap l r v.heap) (west : Written v.heap l true y)
    (east : Written v.heap r false z) (hi : y.hi.matches τ true (.selected c))
    (lo : z.lo.matches τ false (.selected c)) (go : swapTop.Runs v u 9 v.size)
    (head : u.reg (port 0) = .ptr r.site.addr) (bank : saved u = saved v)
    (resL : Resident x sd ext u y) (resR : Resident x sd ext u z) :
    let spent := openColumns L c.left.1 c.right.1
    spent ≤ fuel ∧ LiveJobs x sd τ ext base m U L u
      (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done (fuel-spent) := by
  obtain ⟨bound,active⟩ := active_split a.1 src (a.2.1.cap a.1.1) run fork free fits reg size land
    west east hi lo go head bank
  have rest := a.2.2.split a.1.1 src fork reg land west east go head bank free.real.2
  refine ⟨bound,active,a.2.1.split src fork free fits west east,?_⟩
  intro b mb
  rcases List.mem_cons.mp mb with rfl|mb
  · exact resR
  rcases List.mem_cons.mp mb with rfl|mb
  · exact resL
  exact rest _ mb

theorem children (a : LiveJobs x sd τ f base m U L s (j::js) done fuel)
    (cur : Second.Bracketed x sd τ s (j::js)) (inc : Seed.Contains f base)
    (lane : LaneAccess x sd f τ S) (outer : LaneAccess x (!sd) f τ T)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (src : Source x sd τ s j w g n)
    (run : popProbe.Runs s t (k+64) (j.cap s)) (fork : Fork s t j w g n i l r)
    (free : q.colors.Uncolored (i+1)) (fits : Fits j c i free.real.2)
    (reg : v.reg = t.reg) (size : v.size ≤ t.size)
    (land : Landed x (!sd) τ c t.heap l r v.heap) (west : Written v.heap l true y)
    (east : Written v.heap r false z) (hi : y.hi.matches τ true (.selected c))
    (lo : z.lo.matches τ false (.selected c)) (guards : Guarded x (!sd) τ c l r v.heap)
    (wl : Inscribed x (!sd) v.heap y.hi) (wr : Inscribed x (!sd) v.heap z.lo)
    (left : Wall f y.hi) (right : Wall f z.lo)
    (go : swapTop.Runs v u 9 v.size)
    (head : u.reg (port 0) = .ptr r.site.addr) (bank : saved u = saved v) :
    let spent := openColumns L c.left.1 c.right.1
    let jobs := eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js
    spent ≤ fuel ∧ LiveJobs x sd τ f base m U L u jobs done (fuel-spent) ∧
      Second.Bracketed x sd τ u jobs := by
  have pre := a.layout.1
  have after := cur.split pre outer.chain gp dis src fork reg land west east guards go head bank free.real.2
  have res := a.2.2 _ List.mem_cons_self
  have sub : Seed.Contains f (g.erase j.z.addr) := fun _ _ lk => fork.interior pre _ _ (inc _ _ lk)
  obtain ⟨le,re⟩ := fork.ends (a.1.2.2.2.1 _ List.mem_cons_self) lane sub free
  obtain ⟨ol,or_,same,sl,sr⟩ := fork.frames pre reg land west east go
  obtain ⟨hl,hr,_⟩ := fork.swapped reg west east go
  obtain ⟨fl,fr⟩ := fork.flags res.flags reg bank west east
  have newL := west.readBound outer.pin le sl wl left
  have newR := east.readBound outer.pin re sr wr right
  obtain ⟨_,_,_,br,_⟩ := id fork
  obtain ⟨yl,zh,_⟩ := br.allocation.fields src.plain west east
  have oldL : ReadBound x sd f u.heap y.lo := yl.symm ▸ res.readBound same (by simp)
  have oldR : ReadBound x sd f u.heap z.hi := zh.symm ▸ res.readBound same (by simp)
  have resL := resident_of_bounds (straddles_of_cursors (after _ (.tail _ List.mem_cons_self))) fits.2.1 outer
    (west.tree ol) hl fl oldL newL
  have resR := resident_of_bounds (straddles_of_cursors (after _ List.mem_cons_self)) fits.2.2 outer
    (east.tree or_) hr fr newR oldR
  obtain ⟨bound,live⟩ := live_split a src run fork free fits reg size land west east hi lo go head bank resL resR
  exact ⟨bound,live,after⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
