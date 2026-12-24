module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Front
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.GapShoot
public import DCH.Unified.Merger.TwoPhaseEngine.ScanWindow
import Mathlib.Tactic

/-! Use exposed locator caches in the detection bank for both rays, including a
pivot whose raw bracket lies entirely inside a covered run. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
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


def Located (x : Data) (sd : Bool) (τ : Params) (s : State) (p : Point) :=
  ∃ a b, a ∈ x.lane sd ∧ b ∈ x.lane sd ∧ Ribbon.Gap x sd a b ∧
    (a.eval τ).1 ≤ p.1 ∧ p.1 < (b.eval τ).1 ∧
    bankRegs s 13 = .ptr a.cache ∧ bankRegs s 12 = .ptr b.cache

def pushClear : Routine (R_tp+R_tp) 10 :=
  .seq (Fin.castAdd R_tp (port 27))
    (RegisterMap.program (Ribbon.shoot true) (Banks.right R_tp R_tp)) (swapTop.bank R_tp)

theorem pushClear_runs (fork : Fork s t j w g n i l r)
    (src : Source x sd τ s j w g n) (layout : Layout base s (j::js) [] bottom)
    {q : PayloadQuery j.state j.a j.d} (free : q.colors.Uncolored (i+1))
    (fit : Fits j c i free.real.2)
    (same : y.heap = t.heap) (pl : bankRegs y 10 = .ptr l.site.addr)
    (pr : bankRegs y 11 = .ptr r.site.addr)
    (found : Located x (!sd) τ y c.origin) (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc)
    (inc : Seed.Contains h base) (pending : Refine.Pending x sd τ j) :
    ∃ (a : State), ∃ scratch left right,
      pushClear.Runs (Banks.store t.reg y.reg y.heap) (Banks.store a.reg scratch a.heap)
        (normalCost c + 10) t.size ∧
      Layout base a (eastJob j c i free.real.2 right :: westJob j c i free.real.2 left :: js) [] bottom ∧
      saved a = saved t ∧ left.hi.matches τ true (.selected c) ∧
      right.lo.matches τ false (.selected c) ∧
      siteReserve left = siteReserve l.site ∧ siteReserve right = siteReserve r.site ∧
      (∃ g', Refine.Written g' l true left ∧ Refine.Written g' r false right) ∧
      NormalEffect x sd τ h s a j js w g n i left right loc c := by
  obtain ⟨a₁,a₂,ml,mr,gap,low,high,pa,pb⟩ := found
  have lane := data.contact.other
  have pin := lane.pin
  have sub : Seed.Contains h (g.erase j.z.addr) := fun _ _ lk => fork.interior layout _ _ (inc _ _ lk)
  obtain ⟨west,east⟩ := fork.setup_base pending data.contact.lane sub free fit
  obtain ⟨endsL,endsR⟩ := fork.ends pending data.contact.lane sub free
  obtain ⟨mid,pre,post,eq,_⟩ := pin.between lane.chain ml mr (low.trans_lt high)
  let v : ColumnRay.Window := ⟨pre,a₁,a₂,post⟩
  have shape : x.lane (!sd) = v.left ++ mid ++ v.right := by
    simpa [v,ColumnRay.Window.left,ColumnRay.Window.right] using eq
  have incl : v.all.Sublist (x.lane (!sd)) := by
    rw [shape,List.append_assoc]
    exact (List.Sublist.refl v.left).append (List.sublist_append_right _ _)
  have sorted := upperChain_increasing T
  rw [←lane.chain.order,List.pairwise_map] at sorted
  have br : Exact.Bracket τ v c.origin := ⟨sorted.sublist incl,low,high⟩
  have lv : loc (v.l.eval τ) = v.l := access.inverse _ ml
  have rv : loc (v.r.eval τ) = v.r := access.inverse _ mr
  have cover : ∀ z ∈ v.all, z.eval τ ∈ UpperChain T := by
    rw [←lane.chain.order]
    exact fun _ m => List.mem_map_of_mem (incl.subset m)
  have adj : v.l.eval τ ∈ ClippedChain T ∅ := by
    rw [Contact.raw_chain,←mem_upperChain,←lane.chain.order]
    exact List.mem_map_of_mem ml
  obtain ⟨_,_,_,branch,_⟩ := id fork
  have through : Seed.Contains h t.heap := fun _ _ lk => branch.sub _ _ (sub _ _ lk)
  have pair : Ribbon.Ready x (!sd) τ h t.heap c l r v :=
    ⟨data.clipped.1,data.clipped.2,through,gap,br,west,east,endsL,endsR,
      branch.left,branch.right,branch.separate⟩
  rw [←same] at pair
  obtain ⟨z,k,mid,aL,bL,rtL,aR,bR,rtR,go,_,cl,cr,keys,_,dl,dr,guard,lineL,lineR,
    ctL,oriL,wlL,ctR,oriR,wlR,pay⟩ := Ribbon.shoot_runs (east:=true) pair pl pr pa pb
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
  refine ⟨a,z.reg,left,right,?_,lay,bank,ml,mr,rl,rr,⟨_,wl,wr⟩,?_⟩
  rotate_left
  · refine ⟨t,l,r,z.heap,fork,wl,wr,
      by rw [la];exact after.west,⟨_,adj,br.left,by rw [ra,lv];exact after.left⟩,keep,
      b,v,rfl,rfl,land,guard,br,cover,lv,rv,il,ir,wallL,wallR,swap,bank,hitL,hitR⟩
  exact (Routine.seq_runs _ (Banks.right_runs (a:=t.reg) go) (swapTop.bank_runs z.reg swap)).mono
    (by unfold normalCost Wing.C_clip_base Wing.rayBase at *;omega) (by omega)

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
