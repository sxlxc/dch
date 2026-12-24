module
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseActive
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase ColumnRay MergerBands MergerCharges
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Refine ArchiveWindow SplitterFast
open scoped Classical

variable {S T : Finset Point} {L H : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S L tab)} {b : Bool} {τ : Params} {base f : Heap} {x : Data}
  {ys zs : List SiteData} {start v : State} {regs : Fin R_win → Word}
  {raw : List (SiteBand S T H)} {j : Refine.Job T S L} {js : List (Refine.Job T S L)}
  {size : ℕ} {mode : BandJob → HeldSegment S L tab → Prop}
  {rel : SiteBand S T H → SiteData → Prop}

def probeLimit (start : State) (size count : ℕ) :=
  start.size + (10+4*size+3*count) + 6 + fastSplitter.C * (1+(size+2))

theorem Constructed.probe_cap (built : Constructed x b τ base zs blocks start regs v ys)
    (d : Repaired raw) (p : d.Packet size)
    (stack : CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse)
    (mem : j ∈ jobs blocks ys) : j.cap v ≤ probeLimit start size blocks.length := by
  obtain ⟨len,room⟩ := d.source_size p stack built.1.models
  obtain ⟨_,_,run⟩ := built.2.2
  have sz : v.size ≤ start.size + capacity ys + C_col_space*(1+width ys.reverse) := run.output_size
  have m := List.mem_map_of_mem (f:=Refine.Job.z) mem
  rw [(jobs_sites built.1.models).1,List.mem_reverse] at m
  obtain ⟨pre,post,eq⟩ := List.append_of_mem m
  simp only [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at len
  have small : j.z.entries.length ≤ size+2 := by
    rw [SiteData.entries,List.length_zip,List.length_map]
    exact (min_le_right ..).trans (by omega)
  unfold Refine.Job.cap probeLimit
  split
  · omega
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.add_le_add_left small _))

/-- The physical head of a constructed reverse stack can be dispatched
without a stability assumption, including when it has a real splitter.
A split exposes the certificate and the remaining two probe budgets. -/
theorem Constructed.probe_runs (built : Constructed x b τ base zs blocks start regs v ys)
    (d : Repaired raw) (p : d.Packet size)
    (stack : CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (pin : PinnedLane x base b) (cache : ∀ a ∈ x.lane b, Access.Cache base a)
    (cuts : ∀ k ∈ L, k.Local (upperClosure T) (upperClosure S))
    (layout : Refine.Layout f v (jobs blocks ys) []) (eq : jobs blocks ys = j::js) :
    let cap := probeLimit start size blocks.length
    ∃ t k sites w g n, ∃ q : PayloadQuery j.state j.a j.d,
      Source x b τ v j w g n ∧ popProbe.Runs v t (k+64) (j.cap v) ∧
      SweepAudit popProbe v t (k+64) cap ∧
      TreeBill.Trace (siteReserve j.z) (archiveReserve sites) [(k,opFee)] ∧
      ((∃ y, ∃ stop : PayloadPause q, sites = [y] ∧ Parked x b τ (Phase.ready v w) t j w y stop ∧
        t.reg (port 0) = t.reg (slot (arg 8))) ∨
      (∃ i l r, ∃ free : q.colors.Uncolored (i+1), ∃ c,
        Fork v t j w g n i l r ∧ sites = [l.site,r.site] ∧
        t.reg (port 0) ≠ t.reg (slot (arg 8)) ∧ Fits j c i free.real.2 ∧
        1 + probeBudget T j.a.point.1 c.origin.1 + probeBudget T c.origin.1 j.d.point.1 ≤ j.budget)) := by
  have m : j ∈ jobs blocks ys := by rw [eq];exact List.mem_cons_self
  have cap := built.probe_cap d p stack m
  obtain ⟨⟨q⟩,w,g,n,src⟩ := built.ready chain pin cache (d.widths stack) layout eq
  obtain ⟨t,k,sites,go,pay,ans⟩ := src.dispatch q
  refine ⟨t,k,sites,w,g,n,q,src,go,sweep_audit (go.mono le_rfl cap),
    .cons (TreeBill.weighted (by rw [←Nat.add_assoc];exact pay)) (.nil _),?_⟩
  rcases ans with parked|⟨i,l,r,free,fork,out,ne,_⟩
  · exact .inl parked
  obtain ⟨roof,above⟩ := d.positive cuts stack built.1.models _ m
  obtain ⟨c,fits,dec⟩ := fork.resolve src free (sharpWindows T (discretize S L)) roof above
  exact .inr ⟨i,l,r,free,c,fork,out,ne,fits,dec⟩

end DCH.Unified.Merger.TwoPhaseEngine.Second
