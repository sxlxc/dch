module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPair
import Mathlib.Tactic

/-! A single supplied cut address gives both physical fences and the
entire run of owner marks. The selected lane interval includes the
two exterior fingers and no other unmarked vertices. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

variable {low_ : Choice job false} {high_ : Choice job true}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {west : low_.Input} {east : high_.Input} {m : Mem}
  {sd : Bool} {z' : Choice job d} {j : Fin 10}

theorem bracket_span (br : DisjointCore.Bracket vs c lo hi) :
    ∃ pre mid tail, vs = pre ++ (lo :: mid ++ [hi]) ++ tail ∧
      mid ≠ [] ∧ (∀ v, v ∈ mid ↔ v ∈ vs ∧ v.shortcut = some c.addr) := by
  obtain ⟨τ,order,run⟩ := br.run.exists
  obtain ⟨pre,post,e⟩ := List.append_of_mem br.left
  obtain ⟨v,mv,mark⟩ := br.nonempty
  have lt := (run _ mv).mp mark
  have lh := lt.1.trans lt.2
  have ord := order
  rw [e,List.pairwise_append,List.pairwise_cons] at ord
  have mem : hi ∈ post := by
    have m := br.right
    rw [e] at m
    rcases List.mem_append.mp m with m | m
    · exact (lh.not_ge (ord.2.2 _ m _ List.mem_cons_self).le).elim
    exact List.mem_of_ne_of_mem (fun eq => lh.ne (congrArg (fun x : Loc => (x.eval τ).1) eq.symm)) m
  obtain ⟨mid,tail,ne⟩ := List.append_of_mem mem
  have eq : vs = pre ++ (lo :: mid ++ [hi]) ++ tail := by simp [e,ne]
  rw [ne,List.pairwise_append,List.pairwise_cons] at ord
  have all (q : Loc) : q ∈ mid ↔ q ∈ vs ∧ q.shortcut = some c.addr := by
    constructor
    · intro m
      have mq : q ∈ vs := by simp [eq,m]
      exact ⟨mq,(run _ mq).mpr ⟨ord.2.1.1 _ (List.mem_append_left _ m),
        ord.2.1.2.2.2 _ m _ List.mem_cons_self⟩⟩
    intro m
    have lt := (run _ m.1).mp m.2
    have hit := m.1
    rw [e,ne] at hit
    rcases List.mem_append.mp hit with h|h
    · exact (lt.1.not_ge (ord.2.2 _ h _ List.mem_cons_self).le).elim
    rcases List.mem_cons.mp h with rfl|h
    · exact (br.neLeft m.2).elim
    rcases List.mem_append.mp h with h|h
    · exact h
    rcases List.mem_cons.mp h with rfl|h
    · exact (br.neRight m.2).elim
    exact (lt.2.not_ge (ord.2.1.2.2.1.1 _ h).le).elim
  exact ⟨_,_,_,eq,fun e => by simpa [e] using (all v).mpr ⟨mv,mark⟩,all⟩

namespace Choice
variable {i : ℕ}

def Focus (z : Choice job d) (g : Heap) (i : ℕ) : Prop :=
  ∃ c lo hi mid, z.cs = [c] ∧ c.addr = i ∧ z.vs = lo :: mid ++ [hi] ∧ mid ≠ [] ∧
    (∀ v, v ∈ mid ↔ v ∈ job.data.lane d ∧ v.shortcut = some i) ∧
    ∃ r l h, g.lookup i = some r ∧ g.lookup lo.cache = some l ∧ g.lookup hi.cache = some h ∧
      r 8 = .ptr lo.cache ∧ r 9 = .ptr hi.cache ∧ l 6 = .ptr lo.addr ∧ h 6 = .ptr hi.addr ∧
      z.fingers = ![.ptr i,.nil,.nil,.nil,.ptr i,r 7,.nil,.nil,.nil,.ptr root,r 2,
        .nil,.nil,.nil,.nil,.nil]

theorem focus (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : HeapSub job.ext g) (m : i ∈ (job.data.cuts d).map Cut.addr) :
    ∃ z : Choice job d, z.Focus g i := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,lo,hi,br,⟨l,r,left,right,l6,r6⟩,row,rd,_,_,l8,r9⟩ := job.post.pins _ _ mz
  obtain ⟨pre,mid,tail,span,ne,mark⟩ := bracket_span br
  obtain ⟨c,mc,eq⟩ := List.mem_map.mp (member_surviving job mz)
  obtain ⟨west,east,pieces⟩ := List.append_of_mem mc
  let pick : Choice job d :=
    ⟨west,[c],east,pre,_,tail,by simpa using pieces,span⟩
  have a := surviving_shadow actual edit d
  rw [pieces] at a
  obtain ⟨_,lk,fields⟩ := a.read
  rw [eq] at lk
  cases Option.some.inj (rd.symm.trans lk)
  have before : row 7 = optPtr (west.map Cut.addr).getLast? := congrFun fields 7
  have after_ : row 2 = front (east.map Cut.addr) := congrFun fields 2
  refine ⟨pick,c,lo,hi,mid,rfl,eq,rfl,ne,mark,row,l,r,sub _ _ rd,sub _ _ left,sub _ _ right,
    l8,r9,l6,r6,?_⟩
  rw [before,after_,←eq]
  rfl

end Choice
end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
