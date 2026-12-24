module
public import DCH.Unified.Merger.DisjointCoreFront.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open InitLane (Wide)
open scoped Classical

/-- The second cursor is exclusive and may be nil. -/
def Window (A : Bool → List SiteData) (stop : Word) : Word → List SiteData → Prop
  | cur, [] => cur = stop
  | cur, z::zs => cur = .ptr z.addr ∧ cur ≠ stop ∧
    ∃ b i, ∃ hi : i < (A b).length, (A b)[i] = z ∧
      Window A stop (next ((A b).map SiteData.addr) i) zs

def clearWindow : Routine 35 10 := repeatWhileNeq 0 1 8 (.seq 8 clearIfPresent (rRead 0 1 0))

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h f : Heap} {zs : List SiteData} {s : Wide}

theorem clearWindow_runs (g : Graph x r h) (l : Logical x I H u) (part : Split s.heap h f)
    (win : Window x.archive (s.reg 1) (s.reg 0) zs) :
    ∃ t k y, clearWindow.Runs s t (20*zs.length+1) s.size ∧ t.reg 0 = s.reg 1 ∧
      t.reg 1 = s.reg 1 ∧ bank t = bank s ∧ Split t.heap k f ∧ k.keys = h.keys ∧
      Graph y r k ∧ Logical y I H u ∧ Sweep x y zs := by
  induction zs generalizing x s h with
  | nil =>
    change s.reg 0 = s.reg 1 at win
    exact ⟨s,h,x,whileNeq_done win,win,rfl,rfl,part,rfl,g,l,rfl,fun _ _ _ _ e => e,by simp⟩
  | cons z zs ih =>
    rw [Window] at win
    obtain ⟨cur,ne,b,i,hi,eq,rest⟩ := win
    have m : z ∈ x.both := by
      have n : z ∈ x.archive b := eq ▸ List.getElem_mem hi
      cases b
      · exact List.mem_append_left _ n
      exact List.mem_append_right _ n
    obtain ⟨v,k,y,go,a,c,save,sp,keys,graph,logic,done_⟩ := clearIfPresent_runs g l part m cur
    have arch := congrArg Data.archive done_.same
    change y.archive = x.archive at arch
    have rows := (graph.resident b).rows
    rw [arch] at rows
    have read := (rows i hi).1
    rw [eq] at read
    have step := rRead_runs v 0 1 0 (a.trans cur) (sp.read read)
    let w := v.put 0 (next ((x.archive b).map SiteData.addr) i)
    have end_ : w.reg 1 = s.reg 1 := c
    have tail : Window y.archive (w.reg 1) (w.reg 0) zs := by rw [arch,end_];exact rest
    obtain ⟨t,j,q,run,pos,last,back,split,dom,g',l',sw⟩ := ih (s:=w) graph logic sp tail
    have sz : w.size ≤ s.size := go.output_size
    have keep : bank w = bank v := by funext n;fin_cases n <;> rfl
    refine ⟨t,j,q,(whileNeq_step ne (Routine.seq_runs 8 go step) run).mono
      (by simp;omega) ?_,pos.trans end_,last.trans end_,back.trans (keep.trans save),
      split,dom.trans keys,g',l',done_.cons sw⟩
    exact max_le (max_le le_rfl (max_le le_rfl go.output_size)) (max_le sz sz)

theorem clearWindow_safe {b : Bool} {j : ℕ} (g : Graph x r h) (l : Logical x I H u)
    (part : Split s.heap h f) (win : Window x.archive (s.reg 1) (s.reg 0) zs)
    (len : zs.length ≤ 24)
    (cover : ∀ o ∈ owners x, ∀ d, (x.lane b)[j]? = some (o.dst d) →
      o ∈ zs.filterMap SiteData.owner) :
    ∃ t k y, clearWindow.Runs s t 481 s.size ∧ Split t.heap k f ∧ k.keys = h.keys ∧
      Graph y r k ∧ Logical y I H u ∧ Sweep x y zs ∧ ∀ i d, y.jump b i d ≠ some j := by
  obtain ⟨t,k,y,run,_,_,_,sp,keys,graph,logic,done_⟩ := clearWindow_runs g l part win
  exact ⟨t,k,y,run.mono (by omega) le_rfl,sp,keys,graph,logic,done_,done_.no_target l cover⟩

end DCH.Unified.Merger.DisjointCoreFront
