module
public import DCH.Unified.Merger.TwoPhaseEngine.LiveJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine DCH.Unified.JoinDelete DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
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



def Cursors (x : Data) (b : Bool) (τ : Params) (v : State) (j : Refine.Job T S L) :=
  ∃ a ∈ x.lane (!b), ∃ d ∈ x.lane (!b),
    field v.heap j.z.addr 7 = .ptr a.addr ∧ field v.heap j.z.addr 8 = .ptr d.addr ∧
    a.eval τ ∈ ClippedChain S L ∧ d.eval τ ∈ ClippedChain S L ∧
    (a.eval τ).1 < j.a.point.1 ∧ j.d.point.1 < (d.eval τ).1 ∧
    (∀ p ∈ UpperChain (discretize S L), (a.eval τ).1 < p.1 → j.a.point.1 < p.1)

variable {w : Word} {g : Heap} {n i : ℕ} {l r : ColumnRay.Shot} {t : State}

theorem Cursors.fork (cur : Cursors x b τ v j) (src : Source x b τ v j w g n)
    (fork : Fork v t j w g n i l r) :
    ∃ a ∈ x.lane (!b), ∃ d ∈ x.lane (!b), l.l = .ptr a.addr ∧ r.r = .ptr d.addr ∧
      a.eval τ ∈ ClippedChain S L ∧ d.eval τ ∈ ClippedChain S L ∧
      (a.eval τ).1 < j.a.point.1 ∧ j.d.point.1 < (d.eval τ).1 ∧
      (∀ p ∈ UpperChain (discretize S L), (a.eval τ).1 < p.1 → j.a.point.1 < p.1) := by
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

end DCH.Unified.Merger.TwoPhaseEngine.Second
