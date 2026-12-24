module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekChosen
import Mathlib.Tactic

/-! Both endpoint probes follow from the unspaced graph and the scheduled marker gaps. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open Seek
variable {J : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {job : Job} {js : List Job} {old src : Data} {P : Data → Heap → Prop}

theorem at_level (a : Supplied J G name root x h) (lab : Relabeled src x)
    (mask : Compressed x h g) (site : OnSpine src job)
    (facts : ProbeFacts x (painted τ J G) τ job.lane)
    {m : Opening x (fun τ => painted τ J G) job.lane τ}
    (detail : Details τ job m) (span : m.lo.1 ≤ m.hi.1) :
    Chosen x (painted τ J G) τ job.lane true g job.west m.lo.1 ∧
      Chosen x (painted τ J G) τ job.lane false g job.east m.hi.1 := by
  obtain ⟨west,east⟩ := a.pair lab mask site
  obtain ⟨⟨p,low,lo⟩,⟨q,high,hi⟩,u,mu,v,mv,l,r⟩ := detail
  have first_ := Border.Sequence.retag_match (links:=lab.tags) low
  have second := Border.Sequence.retag_match (links:=lab.tags) high
  have left := Seek.chosen a.state mask facts west p first_ true lo ⟨u,mu,v,mv,l,span.trans_lt r⟩
  have right := Seek.chosen a.state mask facts east q second false (pt:=m.hi)
    (by cases eq : job.own <;> simpa [eq] using hi)
    ⟨u,mu,v,mv,l.trans_le span,r⟩
  exact ⟨left,right⟩

theorem probed (a : Supplied J G name root x h)
    (ex : Executing (fun τ => painted τ J G) P old src x h (job::js)) (mask : Compressed x h g) :
    ∃ ll rr, Probed x (fun τ => painted τ J G) job g ll rr := by
  obtain ⟨lab⟩ := ex.label
  have site := ex.hosted job List.mem_cons_self
  have left := (a.pair lab mask site).1.vertex
  have fixed := (Seek.facts a job.lane).and ex.input
  obtain ⟨τ,fact,m,detail,span⟩ := fixed.exists
  obtain ⟨⟨ll,lo,wl⟩,⟨rr,hi,wr⟩⟩ := at_level a lab mask site fact detail span
  refine ⟨ll,rr,lo,hi,⟨_,mem_all left,rfl,rfl⟩,?_⟩
  filter_upwards [fixed] with t fresh
  obtain ⟨geo,n,details,width⟩ := fresh
  obtain ⟨⟨l,one,h₁⟩,⟨r,two,h₂⟩⟩ := at_level a lab mask site geo details width
  have nd := (a.lanes job.lane).unique
  obtain rfl := Seek.unique nd lo one wl.present h₁.present
  obtain rfl := Seek.unique nd hi two wr.present h₂.present
  exact ⟨n,⟨details,width⟩,h₁,h₂⟩

theorem access (step : Preserved (fun τ => painted τ J G) root P)
    (sup : ∀ {x h}, P x h → Supplied J G name root x h) :
    Access (fun τ => painted τ J G) root P src where
  preserved := step
  state s := ⟨(sup s).state,(sup s).links,(sup s).allowed⟩
  header s := (sup s).header
  probe ex := probed (sup ex.represented) ex

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
