module
public import DCH.Unified.Merger.DisjointCoreWindow.SiteBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open MergerBands

def R_win := 124 + spare
theorem width : R_core ≤ R_win := Nat.add_le_add_right (by decide : 35 ≤ 124) _

def gatherSites : Routine 89 10 := Banks.feed (readNeighborhood.toRoutine 8) siteBank 0 0
def gatherAll : Routine 124 10 := Banks.feed disconnectAndRead gatherSites 1 0
def prepareAndReadRoutine : Routine R_win 10 := gatherAll.bank spare

def windowBank (s : Store R_win 10) := s.base (R:=124) (K:=spare)
def mainBank (s : Store R_win 10) := leftStore (m:=35) (n:=89) (windowBank s)
def detailBank (s : Store R_win 10) := rightStore (m:=35) (n:=89) (windowBank s)
def nearBank (s : Store 89 10) := leftStore (m:=35) (n:=54) s
def hitBank (s : Store 89 10) := rightStore (m:=35) (n:=54) s

structure DirectRead (x : Data) (a : Anchors) (lo hi : Loc) (t : Store 89 10) : Prop where
  neighborhood : Neighborhood x lo hi a (nearBank t)
  affected : ∃ tab, AffectedRead x lo a.pivot hi tab (hitBank t) ∧
    ∀ v ∈ x.all, IndexedLoc t.heap v (tab v)

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable} {lo hi : Loc}
  {I : Inputs} {K : Finset Point} {u : Name} {a : Anchors} {b : Bool}

theorem gatherSites_runs {s : Store 89 10} (live : LiveGraph x r h g tab)
    (part : Split s.heap g f) (rd : Readable h a) (cur : s.reg 0 = .ptr a.pivot.addr)
    (n : DisjointCoreFront.Neighbors x b a lo hi) :
    ∃ t, gatherSites.Runs s t 206 s.size ∧ t.heap = s.heap ∧ DirectRead x a lo hi t := by
  obtain ⟨v,first,hp,zero,_,_,out⟩ := readNeighborhood_runs (s:=nearBank s) live part rd cur n
  let w := Store.put (⟨(hitBank s).reg,v.heap⟩ : Store 54 10) 0 (v.reg 0)
  have sp : Split w.heap g f := by change Split v.heap _ _;rw [hp];exact part
  obtain ⟨t,second,eq,res⟩ := siteBank_runs (s:=w) live sp rd (zero.trans cur) n
  have run := Banks.feed_runs 0 0 first second
  rw [show Banks.store (nearBank s).reg (hitBank s).reg (nearBank s).heap = s from
    joinStores (m:=35) (n:=54) s] at run
  have sz : v.size ≤ s.size := first.output_size
  have same : t.heap = v.heap := eq
  refine ⟨_,run.mono le_rfl (max_le le_rfl (max_le sz sz)),same.trans hp,?_,?_⟩
  · rw [nearBank,leftStore_join,same];exact out
  rw [hitBank,rightStore_join]
  refine ⟨tab,res,fun q m => live.indexed (f:=f) m ?_⟩
  change Split t.heap g f
  rw [same,hp];exact part

theorem prepareAndReadRoutine_runs {D : Directory} {s : Store R_win 10} {G : Finset Point}
    {p : Point} {xs : List Point} {low : Bool} {J : Inputs} {cost : ℕ}
    (rep : CoreRep D r I K u cost h) (edit : PerturbedEdit I K b p xs J G low)
    (part : Split s.heap h f) (cur : (mainBank s).reg 0 = .ptr (u p))
    (root : (mainBank s).reg 9 = .ptr r) :
    ∃ t w y a lo hi, prepareAndReadRoutine.Runs s t 305 (C_core * volume I + f.keys.card) ∧
      w.keys = h.keys ∧ CoreRep D r I K u cost w ∧
      PreparedWindow D r I K u cost b p ((mainBank s).reg 1) w f y a lo hi (mainBank t) ∧
      DirectRead y a lo hi (detailBank t) ∧
      ∃ before tab old, LiveGraph before r old h tab ∧ before.lane = y.lane ∧ before.cuts = y.cuts := by
  obtain ⟨v,w,y,a,lo,hi,first,keys,rep',ready,origin⟩ := prepareWindow_runs rep edit part cur root
  obtain ⟨_,_,live,rd,_⟩ := ready.layout
  let q := Store.put (⟨(detailBank s).reg,v.heap⟩ : Store 89 10) 0 (v.reg 1)
  obtain ⟨t,second,eq,res⟩ := gatherSites_runs (s:=q) live ready.frame rd ready.regs.center ready.near
  have run := Banks.feed_runs 1 0 first second
  have size : s.size ≤ C_core * volume I + f.keys.card := by
    rw [Store.size,part.size];exact Nat.add_le_add_right rep.live_space _
  have sz : v.size ≤ s.size := first.output_size
  let z := Banks.store v.reg t.reg t.heap
  have full : gatherAll.Runs (windowBank s) z 305 s.size := by
    rw [show Banks.store (mainBank s).reg (detailBank s).reg (mainBank s).heap = windowBank s
      from joinStores (m:=35) (n:=89) (windowBank s)] at run
    exact run.mono le_rfl (max_le le_rfl (max_le sz sz))
  let ext := s.extra (R:=124) (K:=spare)
  have call := gatherAll.bank_runs ext full
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  refine ⟨_,w,y,a,lo,hi,call.mono le_rfl size,keys,rep',?_,?_,origin⟩
  · have eq₁ : mainBank (z.extend ext) = v := by
      change leftStore (m:=35) (n:=89) ((z.extend ext).base (R:=124) (K:=spare)) = v
      rw [Store.base_extend]
      unfold z
      rw [leftStore_join,show t.heap = v.heap from eq]
    rw [eq₁];exact ready
  have eq₂ : detailBank (z.extend ext) = t := by
    change rightStore (m:=35) (n:=89) ((z.extend ext).base (R:=124) (K:=spare)) = t
    rw [Store.base_extend]
    unfold z
    rw [rightStore_join]
  rw [eq₂];exact res

end DCH.Unified.Merger.DisjointCoreWindow
