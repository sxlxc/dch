module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanCap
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

open Contact (Bank)
open GuardWindowBridge Schedule
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}

variable {a : State} {left right : SiteData}

theorem Straddles.fork (cur : Straddles x sd τ s.heap j) (src : Source x sd τ s j w g n)
    (fork : Fork s t j w g n i l r) :
    ∃ a ∈ x.lane (!sd), ∃ d ∈ x.lane (!sd), l.l = .ptr a.addr ∧ r.r = .ptr d.addr ∧
      (a.eval τ).1 ≤ j.a.point.1 ∧ j.d.point.1 ≤ (d.eval τ).1 := by
  obtain ⟨_,_,_,br,_,p,q,u,z,hdr,cut⟩ := fork
  have nd := src.nd
  rw [site_parts] at nd
  have off : j.z.addr ∉ j.z.storage := fun m => (List.nodup_cons.mp nd).1
    (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)))
  have rd : g.lookup j.z.addr = some (siteRow j.z p q u z) := by
    rw [←Finmap.lookup_union_right off,←cut.eq,Finmap.lookup_insert]
  obtain ⟨a,ma,d,md,west,east,rest⟩ := cur
  refine ⟨a,ma,d,md,br.west.trans ((detached_cursor rd hdr).trans west),br.east.trans ?_,rest⟩
  simp [field,hdr,siteRow] at east
  simpa [field,rd,siteRow] using east

def PresentJobs (x : Data) (sd : Bool) (τ : Params) (h : Heap) (s : State)
    (js : List (Job S T H)) :=
  ∀ j ∈ js, ProbeReady x sd τ h s j ∧ Straddles x sd τ s.heap j

theorem NormalEffect.presentOf (eff : NormalEffect x sd τ h s a j js w g n i left right loc c)
    (src : Source x sd τ s j w g n) (pre : Layout base s (j::js) [] bottom)
    (data : Contact.Input x sd h τ S T H loc) (inc : Seed.Contains h base)
    (active : PresentJobs x sd τ h s (j::js)) (pending : Pending x sd τ j)
    (free : q.colors.Uncolored (i+1)) (fit : Fits j c i free.real.2) :
    PresentJobs x sd τ h a (eastJob j c i free.real.2 right :: westJob j c i free.real.2 left :: js) := by
  obtain ⟨t,l,r,_,fork,west,east,_,_,keep,v,win,rfl,reg,land,guard,br,cover,lv,rv,
    wl,wr,wallL,wallR,go,bank,_⟩ := eff
  have lane := data.other
  obtain ⟨res,cur⟩ := active _ List.mem_cons_self
  have sub : Seed.Contains h (g.erase j.z.addr) := fun _ _ lk => fork.interior pre _ _ (inc _ _ lk)
  obtain ⟨le,re⟩ := fork.ends pending data.lane sub free
  obtain ⟨ol,or_,same,sl,sr⟩ := fork.frames pre reg land west east go
  obtain ⟨hl,hr,_,swapped⟩ := fork.swapped reg west east go
  obtain ⟨fl,fr⟩ := fork.flags res.flags reg bank west east
  have newL := west.readBound lane.pin le sl wl wallL
  have newR := east.readBound lane.pin re sr wr wallR
  obtain ⟨_,pop,held,branch,_⟩ := id fork
  obtain ⟨yl,zh,_⟩ := branch.allocation.fields src.plain west east
  have oldL : ReadBound x sd h a.heap left.lo := yl.symm ▸ res.readBound same (by simp)
  have oldR : ReadBound x sd h a.heap right.hi := zh.symm ▸ res.readBound same (by simp)
  obtain ⟨u,mu,d,md,lo,hi,low,high⟩ := cur.fork src fork
  obtain ⟨ya,za,_⟩ := west.headers east
  have after := swapped guard
  have mem (z : Loc) (m : z ∈ win.all) (inv : loc (z.eval τ) = z) : z ∈ x.lane (!sd) :=
    inv ▸ data.mem _ (by rw [Contact.raw_chain];exact mem_upperChain.mp (cover z m))
  have lc : Straddles x sd τ a.heap (westJob j c i free.real.2 left) :=
    ⟨_,mu,_,mem _ (by simp [Window.all,ColumnRay.Window.right]) rv,
      by simpa only [westJob,ya] using after.west.trans lo,
      by simpa only [westJob,ya] using after.right,low,br.right.le⟩
  have rc : Straddles x sd τ a.heap (eastJob j c i free.real.2 right) :=
    ⟨_,mem _ (by simp [Window.all,ColumnRay.Window.left]) lv,_,md,
      by simpa only [eastJob,za] using after.left,
      by simpa only [eastJob,za] using after.east.trans hi,br.left,high⟩
  intro job m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨.resident (resident_of_bounds rc fit.2.2 lane (east.tree or_) hr fr newR oldR),rc⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨.resident (resident_of_bounds lc fit.2.1 lane (west.tree ol) hl fl oldL newL),lc⟩
  obtain ⟨old,bracket⟩ := active job (.tail _ m)
  have eq (k) (mk : k ∈ job.z.ids) := keep k (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem m,mk⟩)
  refine ⟨old.move eq ?_,by simpa only [Straddles,field,eq _ (by simp [site_parts] : job.z.addr ∈ job.z.ids)] using bracket⟩
  have sv : saved v = saved t := by funext k;exact congrFun reg (slot k)
  rw [bank,sv,held,pop]
  simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,Phase.ready,Store.put,
    Function.update_of_ne,and_self]

theorem NormalEffect.present (eff : NormalEffect x sd τ h s a j js w g n i left right loc c)
    (src : Source x sd τ s j w g n) (pre : Layout base s (j::js) [] bottom)
    (data : ScanData x sd τ h S T H loc) (inc : Seed.Contains h base)
    (active : PresentJobs x sd τ h s (j::js)) (pending : Pending x sd τ j)
    (free : q.colors.Uncolored (i+1)) (fit : Fits j c i free.real.2) :
    PresentJobs x sd τ h a (eastJob j c i free.real.2 right :: westJob j c i free.real.2 left :: js) := by
  exact eff.presentOf src pre data.contact inc active pending free fit

end DCH.Unified.Merger.TwoPhaseEngine.Refine
