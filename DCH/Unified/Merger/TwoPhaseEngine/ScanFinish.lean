module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanInstall
public import DCH.Unified.Merger.TwoPhaseEngine.ForkLaunch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact GuardWindowBridge Schedule
variable {a b : Event} {bank1 bank2 u mid v : State} {p d : ColumnRay.Shot}
  {sl sr : OracleArray.Slice (SiteInput S)} {e f : EdgeEquality S T H}
  {events : List Event} {lo hi : ℝ}

theorem Marked.mem {dir : Bool} (m : Marked h p dir) {k : ℕ}
    (hk : k ∈ p.cells dir) : k ∈ h := by
  obtain ⟨_,rd,_⟩ := m.edge
  simp only [Shot.cells,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact Finmap.mem_of_lookup_eq_some m.head
  · exact Finmap.mem_of_lookup_eq_some m.bound
  exact Finmap.mem_of_lookup_eq_some rd

theorem finishInverted_runs (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : bank2.heap = flagged l r t.heap)
    (cut : Deleted (stashHead (reload t bank2)) bank1 bank2 u l r p d τ sl sr)
    (first : Logged x sd h τ false e bank1 u mid events a)
    (second : Logged x sd h τ true f bank2 mid v (a::events) b)
    (inside : Seed.Contains h base) (input : Contact.Input x sd h τ S T H loc)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (roof : RoofSite S T (discretize T H) H lo hi)
    (rangeE : e.point.1 ∈ Set.Icc lo hi) (rangeF : f.point.1 ∈ Set.Icc lo hi) :
    ∃ y z w' g', ((installBoth.bank R_tp).bank R_tp).Runs (held v bank1 bank2)
        (held y bank1 bank2) 79 v.size ∧
      SweepAudit ((installBoth.bank R_tp).bank R_tp) (held v bank1 bank2) (held y bank1 bank2) 79 v.size ∧
      Changes (d.cells false) v.heap g' ∧ Changes (p.cells true) g' y.heap ∧
      Patched y.heap p true z τ e ∧ Patched y.heap d false w' τ f ∧
      saved y (Emit.source 3) = headE (b::a::events) ∧ saved y (arg 5) = .ptr p.site.addr ∧
      (∀ i, StablePort i → saved y i = saved u i) ∧ CrossLives x sd z ∧ CrossLives x sd w' := by
  obtain ⟨ml,mr,sep⟩ := cut.marked fork layout hp
  obtain ⟨posL,posR⟩ := cut.pointers fork
  have reserve := (cut.preserve fork layout hp).1
  have ext : Seed.Contains h u.heap := fun _ _ rd => reserve _ _ (inside _ _ rd)
  obtain ⟨_,_,_,hp1,sv1,i1⟩ := id first
  obtain ⟨_,_,_,hp2,sv2,i2⟩ := id second
  have keep (k) (h0 : k ≠ Emit.source 0) (h1 : k ≠ Emit.source 1)
      (h2 : k ≠ Emit.source 2) (h3 : k ≠ Emit.source 3)
      (h8 : k ≠ Emit.source 8) (h9 : k ≠ Emit.source 9) : saved v k = saved u k := by
    rw [i2.prior _ h0 h1 h2 h3 h8 h9,sv2,i1.prior _ h0 h1 h2 h3 h8 h9,sv1]
  have inc1 : Seed.Contains u.heap mid.heap := hp1 ▸ i1.frame
  have inc2 : Seed.Contains mid.heap v.heap := hp2 ▸ i2.frame
  have both : Seed.Contains u.heap v.heap := fun _ _ rd => inc2 _ _ (inc1 _ _ rd)
  obtain ⟨z,west,cache,fresh,left⟩ := first.boundary input cuts roof rangeE ext inc2 (ml.mono both)
  obtain ⟨w',east,_,_,right⟩ := second.boundary input cuts roof rangeF
    (fun _ _ rd => inc1 _ _ (ext _ _ rd)) (fun _ _ rd => rd) (mr.mono both)
  have off : z.source.cache ∉ d.cells false := by
    have sub := fork.interior layout
    obtain ⟨_,_,_,_,rt⟩ := cut.both
    obtain ⟨_,_,st⟩ := rt.trimmed
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := st.update
    obtain ⟨_,_,_,br,_⟩ := fork
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp cache
    exact fun m => br.off _ (List.mem_append_right _ m)
      (Finmap.mem_of_lookup_eq_some (sub _ _ (inside _ _ lk)))
  obtain ⟨y,g',run,_,a1,a2,pl,pr,head,cur,fixed⟩ := installBoth_runs i2.log i2.next west east
    ((keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans posL)
    ((keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans posR)
    sep (fun m => fresh (mr.mem m)) off
  have go := (installBoth.bank R_tp).bank_runs bank2.reg (installBoth.bank_runs bank1.reg run)
  refine ⟨y,z,w',g',go,sweep_audit go,a1,a2,pl,pr,head,cur,(fun i hi => (fixed _ hi).trans ?_),left,right⟩
  rcases hi with rfl|rfl|rfl|rfl <;> exact keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
