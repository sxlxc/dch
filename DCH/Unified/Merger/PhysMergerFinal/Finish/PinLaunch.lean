module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinFlag
import Mathlib.Tactic

/-! Select a stationary upper-lane seed from the left equality of each old reverse site. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinUndo
open PinCourse DisjointCoreBack.Hull
open FingerTree24Mut (Step)
open CertRefine.Seed (Contains)
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}


variable {s g : Heap} {east : Bool} {next_ : Word}


variable {m n : Late} {i : Fin 24} {z : SiteData} {b₀ : Bool} {zs : List SiteData}
open TieBookWrapper (bit)
open ArchivePath


def header (i : Fin 24) : Fin otherCount := ⟨i.val,by unfold otherCount;omega⟩
def part (i : Fin 24) (j : Fin 35) : Fin otherCount := ⟨24+35*i.val+j.val,by simp only [otherCount] at *;omega⟩
def section_ (i : Fin 24) : List (Fin otherCount) := (List.finRange 35).map (part i)

def Covers (x : Data) (d : Bool) (z : SiteData) (vs : List Loc) :=
  if z.polarity = d then ∃ l ∈ z.lo.line, ∃ pre raw,
    x.lane (!d) = pre ++ l.b::raw ∧ vs = l.b :: raw.filter (visible x)
  else vs = []

structure Ready (x : Data) (d : Bool) (h : Heap) (zs : List SiteData) : Prop where
  links : Links x (!d) h
  rows : WindowQueue.Rows h zs
  closed : ∀ z ∈ zs, z.closed = true
  seed : ∀ z ∈ zs, z.polarity = d → ∃ l ∈ z.lo.line, l.b ∈ x.lane (!d) ∧
    h.lookup l.addr = some (lineRow l) ∧ ¬scalarTag h l.b.addr

def feed : Op otherCount := .seqList [.read 4 2 1,.read 1 2 1,.read 1 1 1,.read 1 6 1]
def choose : Op otherCount := .seq classify (.ifEq 2 5 feed (.clear 1))

theorem choose_runs (a : Ready x d m.heap (z::zs)) (head : m.reg 4 = .ptr z.addr)
    (side : m.reg 5 = bit d) :
    ∃ n vs, choose.exec m = some n ∧ Steady m n ∧ Covers x d z vs ∧
      n.reg 1 = Ends.first vs ∧ Path n.heap true vs := by
  obtain ⟨_,_,rd,lo,_⟩ := a.rows.1
  obtain ⟨y,run,st,tag⟩ := classify_exec head ⟨_,rd,rfl⟩ (a.closed z List.mem_cons_self)
  have site : y.reg 4 = .ptr z.addr := (st.2 4 (by decide) (by decide) (by decide)).trans head
  have save : y.reg 5 = bit d := (st.2 5 (by decide) (by decide) (by decide)).trans side
  by_cases yes : z.polarity = d
  · obtain ⟨l,ml,mv,lk,safe⟩ := a.seed z List.mem_cons_self yes
    obtain ⟨pre,post,cut⟩ := List.append_of_mem mv
    obtain ⟨_,cache,ptr⟩ := a.links.cache _ mv
    refine ⟨y.put 1 (.ptr l.b.addr),l.b :: post.filter (visible x),?_,⟨st.1,?_⟩,
      by rw [Covers,ite_eq_left yes];exact ⟨_,ml,pre,post,cut,rfl⟩,
      by simp [Store.put,Ends.first,front],?_⟩
    · simp +decide [choose,Step.exec,run,tag,save,yes,feed,Step.seqList,site,st.1,rd,siteRow,
        lo,boundRow,show z.lo.line = some l from ml,lk,lineRow,cache,ptr,Store.put,optPtr]
    · intro i a b c;exact (Function.update_of_ne a ..).trans (st.2 _ a b c)
    change Path y.heap _ _
    rw [st.1]; exact a.links.start cut safe
  have diff : bit z.polarity ≠ bit d := by
    cases q : z.polarity <;> rw [q] at yes <;> cases d <;> simp [bit] at *
  refine ⟨y.put 1 .nil,[],?_,⟨st.1,?_⟩,by simp [Covers,yes],by simp [Store.put,Ends.first,front],?_⟩
  · simp [choose,Step.exec,run,tag,save,diff]
  · intro i a b c;exact (Function.update_of_ne a ..).trans (st.2 _ a b c)
  intro _ _ _ m; simp at m

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
