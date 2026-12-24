module
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardProbe
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseActive
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedShoot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word}
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

/-- The bracket in the detection bank is still live. Both outward rays
can use it directly before swapping the headers in the worklist bank. -/
def pushNormal : Routine (R_tp+R_tp) 10 :=
  .seq (Fin.castAdd R_tp (port 27))
    (RegisterMap.program (Wing.shootClipped true) (Banks.right R_tp R_tp)) (swapTop.bank R_tp)

def NormalWindow (x : Data) (sd : Bool) (τ : Params) (loc : Point → Loc)
    (c : PointCertificate S T H) (h : Heap) (l r : ColumnRay.Shot) :=
  ∃ v : ColumnRay.Window, ∃ f,
    Adjacent (ClippedChain T ∅) (v.l.eval τ) (v.r.eval τ) ∧
    loc (v.l.eval τ) = v.l ∧ loc (v.r.eval τ) = v.r ∧
    Exact.Bracket τ v c.origin ∧ (∀ z ∈ v.all, z.eval τ ∈ UpperChain T) ∧
    Wing.ClippedPair x (!sd) τ f h c l r v

def normalCost (c : PointCertificate S T H) :=
  Wing.C_clip_base + 10 + Wing.C_clip_step * openColumns (UpperChain (discretize T H)) c.left.1 c.right.1

/-- The returned sites, pivot bracket and remaining queue are tied to the
same physical ray writes and header exchange. -/
def NormalEffect (x : Data) (sd : Bool) (τ : Params) (ext : Heap) (s a : State) (j : Job S T H) (js : List (Job S T H))
    (w : Word) (g : Heap) (n i : ℕ) (left right : SiteData)
    (loc : Point → Loc) (c : PointCertificate S T H) :=
  ∃ t l r h, Fork s t j w g n i l r ∧ Written h l true left ∧ Written h r false right ∧
    field a.heap left.addr 7 = l.l ∧
    (∃ z ∈ ClippedChain T ∅, z.1 ≤ c.origin.1 ∧ field a.heap right.addr 7 = .ptr (loc z).addr) ∧
    (∀ k ∈ (js.map Job.z).flatMap SiteData.ids, a.heap.lookup k = s.heap.lookup k) ∧
    ∃ (v : State) (win : ColumnRay.Window), v.heap = h ∧ v.reg = t.reg ∧ Landed x (!sd) τ c t.heap l r h ∧
      Wing.Guards h l r win ∧ Exact.Bracket τ win c.origin ∧
      (∀ z ∈ win.all, z.eval τ ∈ UpperChain T) ∧ loc (win.l.eval τ) = win.l ∧ loc (win.r.eval τ) = win.r ∧
      Inscribed x (!sd) h left.hi ∧ Inscribed x (!sd) h right.lo ∧
      Wall ext left.hi ∧ Wall ext right.lo ∧
      swapTop.Runs v a 9 v.size ∧ saved a = saved v ∧
      Wing.RayData x (!sd) left.hi ∧ Wing.RayData x (!sd) right.lo

theorem Fork.pushNormal_runs (fork : Fork s t j w g n i l r)
    (src : Source x sd τ s j w g n) (layout : Layout base s (j::js) done bottom)
    {q : PayloadQuery j.state j.a j.d} (free : q.colors.Uncolored (i+1))
    (fit : Fits j c i free.real.2) (path : Wing.RawPath true T τ h loc)
    (same : y.heap = t.heap) (pl : bankRegs y 10 = .ptr l.site.addr)
    (pr : bankRegs y 11 = .ptr r.site.addr)
    (found : ∃ u ∈ j.z.inner, u.eval τ = (j.state.rows.get i free.real.2).p ∧ Wing.Found true T ∅ τ loc u y)
    (pin : PinnedLane x h (!sd)) (win : NormalWindow x sd τ loc c t.heap l r) :
    ∃ (a : State), ∃ scratch left right,
      pushNormal.Runs (Banks.store t.reg y.reg y.heap) (Banks.store a.reg scratch a.heap)
        (normalCost c) t.size ∧
      Layout base a (eastJob j c i free.real.2 right :: westJob j c i free.real.2 left :: js) done bottom ∧
      saved a = saved t ∧ left.hi.matches τ true (.selected c) ∧
      right.lo.matches τ false (.selected c) ∧
      siteReserve left = siteReserve l.site ∧ siteReserve right = siteReserve r.site ∧
      NormalEffect x sd τ h s a j js w g n i left right loc c := by
  obtain ⟨u,_,org,hit⟩ := found
  rw [←fit.1] at org
  obtain ⟨v,f,adj,lv,rv,br,cover,pair⟩ := win
  obtain ⟨pa,pb⟩ := Wing.raw_caches path hit adj lv rv (org.symm ▸ br)
  rw [←same] at pair
  obtain ⟨z,k,mid,aL,bL,rtL,aR,bR,rtR,go,_,cl,cr,keys,_,dl,dr,guard,lineL,lineR,
    ctL,oriL,wlL,ctR,oriR,wlR,pay⟩ := Wing.shootClipped_runs (east:=true) pair pl pr pa pb
  rw [same] at cl keys
  let b : State := ⟨t.reg,z.heap⟩
  have land : Landed x (!sd) τ c t.heap l r b.heap := ⟨⟨mid,cl,cr⟩,keys,dl,dr⟩
  obtain ⟨left,wl,ml,rl,il,wallL,hitL⟩ := Wing.clipped_written ctL oriL pair.left dl lineL wlL pin
  obtain ⟨right,wr,mr,rr,ir,wallR,hitR⟩ := Wing.clipped_written ctR oriR pair.right dr lineR wlR pin
  obtain ⟨a,swap,head,bank,_⟩ := fork.exchange_runs (u:=b) rfl land
  have size : y.size = t.size := congrArg (fun h : Heap => h.keys.card) same
  have sz : b.size ≤ y.size := go.output_size
  obtain ⟨lay,keep⟩ := layout.split_kept (v:=b) src fork rfl land wl wr swap head bank free.real.2
  have after := (fork.swapped (v:=b) rfl wl wr swap).2.2.2 guard
  obtain ⟨la,ra,_⟩ := wl.headers wr
  refine ⟨a,z.reg,left,right,?_,lay,bank,ml,mr,rl,rr,t,l,r,z.heap,fork,wl,wr,
    by rw [la];exact after.west,⟨_,adj.1,br.left,by rw [ra,lv];exact after.left⟩,keep,
    b,v,rfl,rfl,land,guard,br,cover,lv,rv,il,ir,wallL,wallR,swap,bank,hitL,hitR⟩
  exact (Routine.seq_runs _ (Banks.right_runs (a:=t.reg) go) (swapTop.bank_runs z.reg swap)).mono
    (by unfold normalCost;omega) (by omega)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
