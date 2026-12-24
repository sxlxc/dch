module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Children
import Mathlib.Tactic

/-! A split preserves residence and the pivot table on all remaining jobs. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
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

theorem children (a : LiveJobs x sd τ f base m U L s (j::js) done fuel)
    (cur : Ranged x sd τ s (j::js)) (inc : Seed.Contains f base)
    (lane : LaneAccess x sd f τ S) (outer : LaneAccess x (!sd) f τ T)
    (src : Source x sd τ s j w g n)
    (run : popProbe.Runs s t (k+64) (j.cap s)) (fork : Fork s t j w g n i l r)
    (free : q.colors.Uncolored (i+1)) (fits : Refine.Fits j c i free.real.2)
    (reg : v.reg = t.reg) (size : v.size ≤ t.size)
    (land : Landed x (!sd) τ c t.heap l r v.heap) (west : Refine.Written v.heap l true y)
    (east : Refine.Written v.heap r false z) (hi : y.hi.matches τ true (.selected c))
    (lo : z.lo.matches τ false (.selected c)) (guards : Routed x (!sd) τ c l r v.heap)
    (wl : Inscribed x (!sd) v.heap y.hi) (wr : Inscribed x (!sd) v.heap z.lo)
    (left : Wall f y.hi) (right : Wall f z.lo)
    (go : swapTop.Runs v u 9 v.size)
    (head : u.reg (port 0) = .ptr r.site.addr) (bank : saved u = saved v) :
    let spent := openColumns L c.left.1 c.right.1
    let jobs := eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js
    spent ≤ fuel ∧ LiveJobs x sd τ f base m U L u jobs done (fuel-spent) ∧
      Ranged x sd τ u jobs := by
  have pre := a.layout.1
  have after := cur.split pre src fork reg land west east guards go head bank free.real.2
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
  have resL := resident_of_bounds ((after _ (.tail _ List.mem_cons_self))) fits.2.1 outer
    (west.tree ol) hl fl oldL newL
  have resR := resident_of_bounds ((after _ List.mem_cons_self)) fits.2.2 outer
    (east.tree or_) hr fr newR oldR
  obtain ⟨bound,live⟩ := Index.live_split a src run fork free fits reg size land west east hi lo go head bank resL resR
  exact ⟨bound,live,after⟩

theorem Table.children {a b : SiteData} (tab : Table x sd τ f (j::js))
    (fork : Fork s t j w g n i l r)
    (west : Refine.Written h l true a) (east : Refine.Written h r false b)
    (d : i < j.state.rows.size) :
    Table x sd τ f (eastJob j c i d b :: westJob j c i d a :: js) := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := west
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := east
  intro e m p hp
  rcases List.mem_cons.mp m with rfl|m
  · change p ∈ r.site.inner at hp
    rw [br.xr] at hp
    exact tab j List.mem_cons_self _ (List.mem_of_mem_drop hp)
  rcases List.mem_cons.mp m with rfl|m
  · change p ∈ l.site.inner at hp
    rw [br.xl] at hp
    exact tab j List.mem_cons_self _ (List.mem_of_mem_take hp)
  exact tab _ (.tail _ m) p hp


end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
