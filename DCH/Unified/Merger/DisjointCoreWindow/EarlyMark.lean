module
public import DCH.Unified.Merger.DisjointCoreWindow.EarlyCandidates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}

def earlyMark : Routine R_win 10 := .seq (win 8) earlyPacket markLocators

structure EarlyOwners (x : Data) (a : Anchors) (lo hi : Loc) (xs : List Point)
    (s t : Store R_win 10) : Prop where
  packet : ∃ y, MarkedReplacement x a lo hi xs y t s.heap
  size : t.size = s.size + 4*xs.length
  keep : ∀ i : Fin 124, 16 ≤ i.val → i ≠ 34 → t.reg (win i) = s.reg (win i)

theorem earlyMark_runs
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (input : Supplied D f pkt false xs) :
    ∃ t, earlyMark.Runs s t (82 + xs.length * (208 + 3 * predClock polyOrient))
      (s.size+4*xs.length+1) ∧ EarlyOwners x a lo hi xs s t := by
  have packet : s.reg (win 30) = pkt := (st.regs 30 (by decide)).trans st.stage.packet
  rw [← packet] at input
  obtain ⟨y,first,idx,keep⟩ := earlyPacket_runs (s:=s) st.pivot.1 st.heap st.nodes.1
    (supplied_frame st.apart input)
  obtain ⟨l,m,r⟩ := early_stored st idx keep
  obtain ⟨t,last,res⟩ := markIndexed_runs idx l m r
  refine ⟨t,(Routine.seq_runs (win 8) first last).mono ?_ (max_le le_rfl first.output_size),
    ⟨y,res⟩,?_,fun i a b => (res.keep i (.inr (by omega))).trans (keep i a b)⟩
  · simp only [Nat.mul_add];omega
  obtain ⟨k,_,_,sp,len,_⟩ := res.result
  rw [Store.size,sp.size,len,Nat.add_comm];rfl

def prepareMarked : Routine R_win 10 :=
  .seq (win 8) prepareAndClearOwnersRoutine (.seq (win 8) scrubAndTrim earlyMark)

theorem prepareMarked_runs (rep : CoreRep D r I K u cost h)
    (edit : PerturbedEdit I K b p xs J G false) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ t y x a lo hi, prepareMarked.Runs s t
      (56982 + xs.length * (208 + 3 * predClock polyOrient))
      (C_core * volume I + f.keys.card + 13 + 4*xs.length) ∧
      EarlyOwners x a lo hi xs y t ∧ AllOwners x b a lo hi (packet false b xs) ∧
      ∃ v w saved tab,
        CleanState D r I K u cost b p ((mainBank s).reg 1) h f x a lo hi v y w saved tab ∧
        ∀ ps : MarkList, ps.map Prod.snd = packet false b xs → ∀ᶠ τ in levels,
          removal x b a lo hi (flag x a lo hi ps) =
            expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨v,x,a,lo,hi,one,stage⟩ := prepareAndClearOwnersRoutine_runs rep edit part cur root
  obtain ⟨y,_,_,_,two,clean⟩ := scrubAndTrim_runs stage
  obtain ⟨t,three,post⟩ := earlyMark_runs clean input
  obtain ⟨_,_,model⟩ := cleanLane_runs clean edit input
  have run := Routine.seq_runs (win 8) one (Routine.seq_runs (win 8) two three)
  have l := one.output_size
  have m := two.output_size
  exact ⟨t,y,x,a,lo,hi,run.mono (by omega) (by omega),post,allOwners model edit,
    _,_,_,_,clean,fun _ eq => marked_expiry model edit eq⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
