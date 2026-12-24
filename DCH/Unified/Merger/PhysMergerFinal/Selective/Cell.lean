module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Effect
import Mathlib.Tactic

/-! A single upper cell visits only the enabled vertices before its right endpoint, plus the initial finger. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

variable {pre : List Loc}

def AtEnd (x : Data) (τ : Params) (d : Bool) (point : ℝ) (word : Word) :=
  ∃ pre raw, x.lane d = pre ++ raw ∧ word = Ends.first raw ∧
    (∀ v ∈ pre, Enabled x v → (v.eval τ).1 < point) ∧
    (∀ v ∈ raw, point ≤ (v.eval τ).1)

theorem Part.trans {t : Machine} {m n : ℕ} (a : Part d s y m) (b : Part d y t n) :
    Part d s t (m+n) := by
  intro _ _ tail
  rw [Nat.mul_add,Nat.add_assoc]
  exact a (b tail)

theorem cell (live : LiveGraph x r base g tab) (sv : Survey x r g τ c)
    (chain : spine x = l ++ (z::zs ++ post)) (diff : d ≠ z.polarity)
    (n : ℕ) (cut : x.lane d = pre ++ vs)
    (left : ∀ v ∈ pre, Enabled x v → (v.eval τ).1 < c.hi z)
    (st : Pin.State x g h) (ends : CutEndpoints x h) (sp : Split s.heap h f)
    (a : Port s (Ends.first vs) (z::zs) post) (le : fuel x τ (c.hi z) vs ≤ n) :
    ∃ t k word, Part d s t (n+1) ∧ Split t.heap k f ∧ Pin.State x g k ∧ CutEndpoints x k ∧
      Effect x τ c h k vs [z] ∧ Port t word zs post ∧ AtEnd x τ d (c.hi z) word := by
  induction n using Nat.strong_induction_on generalizing pre vs h s with
  | h n ih =>
    cases vs with
    | nil =>
      obtain ⟨t,run,hp,out⟩ := no_vertex live sv st sp a chain diff
      exact ⟨t,_,_,run.mono (by omega),hp.symm ▸ sp,st,ends,.empty (by simp),out,
        pre,[],cut,rfl,left,by simp⟩
    | cons v vs =>
      have hit := upper_turn live sv st ends sp a chain diff cut
      unfold StepAt at hit
      split at hit
      · rename_i past
        obtain ⟨t,run,hp,out⟩ := hit
        have high : ∀ u ∈ v::vs, c.hi z ≤ (u.eval τ).1 := by
          have ord := sv.sorted d
          rw [cut] at ord
          intro u m
          rcases List.mem_cons.mp m with rfl|m
          · exact past
          exact past.trans ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ m).le
        refine ⟨t,_,_,run.mono (by omega),hp.symm ▸ sp,st,ends,.empty ?_,out,
          pre,v::vs,cut,rfl,left,high⟩
        intro u m _ y my p
        obtain rfl := List.mem_singleton.mp my
        exact fun _ => p.2.not_ge (high _ m)
      rename_i lt
      obtain ⟨t,tail,go,now,skip,part,st',ends',pin,off⟩ := hit
      have low := lt_of_not_ge lt
      have shorter := (skip.fuel low).trans le
      obtain ⟨mid,e,hidden⟩ := skip.split
      have eq : x.lane d = (pre ++ v::mid) ++ tail := by rw [cut,e,List.append_assoc,List.cons_append]
      have ahead : ∀ u ∈ pre ++ v::mid, Enabled x u → (u.eval τ).1 < c.hi z := by
        intro u m en
        rcases List.mem_append.mp m with m|m
        · exact left _ m en
        rcases List.mem_cons.mp m with rfl|m
        · exact low
        exact (hidden u m en).elim
      obtain ⟨y,k,w,rest,out,st'',ends'',res,cursor,at_⟩ :=
        ih _ (show fuel x τ (c.hi z) tail < n by omega) eq ahead st' ends' part now le_rfl
      have mv : v ∈ x.lane d := by simp [cut]
      exact ⟨_,_,_,Part.mono (go.trans rest) (by omega),out,st'',ends'',
        Effect.visit live sv (inAll mv) (by simp [chain]) low pin off (Effect.extend skip res),
        cursor,at_⟩

end DCH.Unified.Merger.PhysMergerFinal.Selective
