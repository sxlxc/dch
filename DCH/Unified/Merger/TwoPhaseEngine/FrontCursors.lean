module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontLaunch
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseCursors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Name)
open PerturbCmp Overlay Filter CutList ColumnRay DisjointCoreTwoPhase
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post

open CertRefine Fusion Refine MergerBands MergerCharges ArchiveWindow Second


theorem reverse_cursors_of_front (change : PerturbedEdit I K b p xs J G flip) (chords : Chords x (!b)) :
    ∀ᶠ τ in levels,
      let T := ((painted τ J G).side (!b)).toFinset
      let H := x.family τ (!b)
      ∀ {tab : CandidateTable ((painted τ J G).side b).toFinset}
        {blocks : List (HeldSegment T H tab)} {ys zs base} {start : State} {regs v mode rel}
        {history : Slab τ (frontSource post)} {raw : List (Bands τ (frontSource post))},
        HistoryStack history raw →
        CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse →
        Constructed data b τ base zs blocks start regs v ys →
        ∀ j ∈ jobs blocks ys, Second.Cursors data b τ v j := by
  filter_upwards [reverse_path_of_front post change chords] with τ path
  intro T H tab blocks ys zs base start regs v mode rel history raw recorded stack built
  obtain ⟨loc,_,mem,read⟩ := path ext (fun _ _ lk => lk)
  have cover : ClippedChain T H ⊆ upperVertices T := by
    intro z m
    rw [←mem_upperChain,←(history.chains (!b)).order]
    exact List.mem_map.mpr ⟨loc z,mem _ m,read.eval _ m⟩
  have cuts := fun k m => (history.fr.rev k m).shrink history.fr.shrink Set.Subset.rfl
  have d := recorded.repaired
  exact built.cursors cover (by rw [Finset.union_comm];exact d.geometry.gp) d.geometry.dis.symm
    cuts (d.widths stack) (d.positive cuts stack built.1.models)


/-- Both starts of a nonempty reverse candidate are obtained from the
physical header and survive the actual pop and splitter dispatch. -/
theorem reverse_initial_launch (change : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (chords : Chords x (!b)) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side b).toFinset
      let T := ((painted τ J G).side (!b)).toFinset
      let H := x.family τ (!b)
      ∀ {tab : CandidateTable S} {blocks : List (HeldSegment T H tab)}
        {ys zs base} {start : State} {regs v mode rel}
        {history : Slab τ (frontSource post)} {raw : List (Bands τ (frontSource post))},
        HistoryStack history raw →
        CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse →
        Constructed data b τ base zs blocks start regs v ys →
        ∀ rest, Seed.Contains ext rest → Refine.Layout rest v (jobs blocks ys) [] →
        ∀ (j : Refine.Job S T H) js, jobs blocks ys = j::js →
        ∀ w g n end_ i l r (c : PointCertificate S T H)
          (q : PayloadQuery j.state j.a j.d) (free : q.colors.Uncolored (i+1)),
          Source data b τ v j w g n → Fork v end_ j w g n i l r → Fits j c i free.real.2 →
          ∃ win p d, Launch data (!b) τ (g.erase j.z.addr) end_.heap c l r win p d ∧
          ∃ a ∈ data.lane (!b), ∃ z ∈ data.lane (!b),
            l.l = .ptr a.addr ∧ r.r = .ptr z.addr ∧
            a.eval τ ∈ ClippedChain T H ∧ z.eval τ ∈ ClippedChain T H ∧
            (a.eval τ).1 < c.origin.1 ∧ c.origin.1 < (z.eval τ).1 ∧
          ∀ ls rs lo hi,
            Wing.Route data (!b) τ (g.erase j.z.addr) c (Wing.full l) true p win.left ls lo →
            Wing.Route data (!b) τ (g.erase j.z.addr) c (Wing.full r) false d win.right rs hi →
            Refine.Aim data (!b) τ c end_.heap l r (shotFuel T H (a.eval τ) c) lo hi := by
  filter_upwards [reverse_cursors_of_front post change chords,reverse_launch_of_front post change legal chords]
    with τ cursors launch
  intro S T H tab blocks ys zs base start regs v mode rel history raw recorded stack built
    rest inc layout j js eq w g n end_ i l r c q free src fork fits
  have live := front_jobs post recorded stack built layout (UpperChain T)
  rw [eq] at live
  have cur := cursors recorded stack built j (by rw [eq];exact List.mem_cons_self)
  obtain ⟨a,ma,z,mz,left,right,west,east,lo,hi,_⟩ := cur.fork src fork
  obtain ⟨win,p,d,ready,aim⟩ := launch rest inc _ _ _ _ _ _ _ live _ _ _ _ _ _ _ _ _ free src fork fits
  have low : (a.eval τ).1 < c.origin.1 := lo.trans fits.2.1.1
  exact ⟨win,p,d,ready,a,ma,z,mz,left,right,west,east,low,lt_trans fits.2.2.1 hi,
    aim a ma left west low.le⟩

end DCH.Unified.Merger.TwoPhaseEngine
