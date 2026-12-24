module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessFrame
public import DCH.Unified.Merger.TwoPhaseEngine.OpenChildren
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

open ColumnRay FingerTree24SplitJoin

/-- Physical open handles, child header order and the pivot cache.
The index is the one returned by the physical splitter. -/
structure Branch (z : SiteData) (initial final : State) (g : Heap) (i : ℕ)
    (l r : ColumnRay.Shot) : Prop where
  handleL : OpenHandle final.heap l
  handleR : OpenHandle final.heap r
  disjoint : l.site.storage.Disjoint r.site.storage
  left : Present final.heap l true
  right : Present final.heap r false
  separate : (l.cells true).Disjoint (r.cells false)
  sub : Seed.Contains (g.erase z.addr) final.heap
  off : ∀ j ∈ l.cells true ++ r.cells false, j ∉ g.erase z.addr
  xl : l.site.inner = z.inner.take i
  xr : r.site.inner = z.inner.drop (i-1)
  sideL : l.site.polarity = z.polarity
  sideR : r.site.polarity = z.polarity
  vertex : (l.bound true).vertex = (r.bound false).vertex
  pivot : ∃ e, (z.entries.take i).getLast? = some e ∧
    (z.entries.drop (i-1)).head? = some e ∧ e.2 = .ptr (l.bound true).vertex.cache
  head : (low final).reg 0 = .ptr l.site.addr
  link : field final.heap l.site.addr 9 = .ptr r.site.addr
  allocation : Allocation g final.heap z i l r
  tail : field final.heap r.site.addr 9 = saved initial (arg 8)
  west : l.l = field g z.addr 7
  east : r.r = field g z.addr 8
  faces : Access.Faces (g.erase z.addr) [l.site,r.site]

theorem split_runs {lane : List Loc} (pivot : PayloadPivot query)
    (bits : ExactColors (z:=z) u.rows.items a.redExit d.blueExit c)
    (ready : Access.ProbeInput s' z prev next lowWord highWord w c g n lane)
    (pos : (low s').reg 0 = .ptr z.addr) :
    let cap := s'.size+6+fastSplitter.C*(1+z.entries.length)
    ∃ t k i l r, (probeBranch z.closed).Runs s' t k cap ∧
      Hardware.Audited (probeBranch z.closed) s' t k cap ∧ saved t = saved s' ∧
      query.colors.Uncolored i ∧ Branch z s' t g i l r ∧
      sliceLen t.heap (true,l.site) + sliceLen t.heap (false,r.site) = n ∧
      k + archiveReserve [l.site,r.site] ≤ siteReserve z + probeFee + 129 ∧
      Access.Origins lane [l.site,r.site] := by
  intro cap
  obtain ⟨t,v,k,sites,run,bank,heap,answer,tail,pay,faces,ori⟩ := Access.probeBranch_runs pos ready
  rcases answer with ⟨covered,_⟩|
    ⟨s₀,i,e,ga,gb,p,q,left,right,rfl,free,last,first,keep,ptr,part,sep,lt,rt,kids,sz,_⟩
  · exact (covered _ ((free_iff query bits _).mpr pivot.free)).elim
  obtain ⟨l,r,el,er,pl,pr,dis,il,ir,sl,sr,vertex,cache,away,inc,lf,rf,west,east,rows⟩ := child_pair kids
  subst left right
  rcases tail with ⟨bad,_⟩|⟨_,_,eq,head,link,rest,_⟩
  · simp at bad
  simp only [List.cons.injEq] at eq
  obtain ⟨rfl,rfl,_⟩ := eq
  have sub := (swapSplit part).erase (Finmap.mem_of_lookup_eq_some ready.head)
  obtain ⟨lhs,rhs⟩ := child_sub part (Finmap.mem_of_lookup_eq_some ready.head) sep inc
  have lt' : OpenHandle t.heap l := by
    rw [heap]
    apply lf.handle (n:=p) lhs
    · rw [take_entries];exact lt
    rw [take_entries];rfl
  have rt' : OpenHandle t.heap r := by
    rw [heap]
    apply rf.handle (n:=q) rhs
    · rw [drop_entries];exact rt
    rw [drop_entries];rfl
  have off : l.site.storage.Disjoint r.site.storage := by rw [lf.heap,rf.heap];exact sep
  refine ⟨t,_,i,l,r,run,Hardware.audited run,bank,(free_iff query bits _).mp free,
    ⟨lt',rt',off,?_,?_,dis,?_,?_,il,ir,sl,sr,vertex,⟨e,last,first,ptr.symm.trans cache⟩,
      head,link,⟨_,_,_,_,_,_,_,swapSplit sub,sep,by rw [heap];exact rows⟩,rest.trans ready.tail.symm,
      by rw [field,ready.head];exact west,by rw [field,ready.head];exact east,faces⟩,?_,by omega,ori⟩
  · rwa [heap]
  · rwa [heap]
  · rw [heap]
    exact fun _ _ rd => inc _ _ (sub.read rd)
  · intro j mj mem
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp mem
    exact away _ mj (Finmap.mem_of_lookup_eq_some (sub.read rd))
  rwa [heap]


end Refine

end DCH.Unified.Merger.TwoPhaseEngine
