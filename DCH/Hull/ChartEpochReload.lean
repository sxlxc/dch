module

public import DCH.Hull.ChartEpochReplay
public import DCH.Hull.ChartEpochReloadPrice
import Mathlib.Tactic

/-! Execute internal rebuilding with the physical scan and initialization
followed by ordered replay and the release of the entire old arena. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Seed
open PointerMachine HeapFrame Parametric Kinetic Cslib.Algorithms.Lean
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ} {U : EpochUpdates S E}
  {A : View S} {P : Stages S K} {j : ℕ}

theorem cursor_runs (s : Buffer K) {old frame : Rows 6} {ps : List Point}
    (points : Entries old (s.reg (io 5)) ps) (num : s.reg (io 3)=.scalar ps.length) :
    ∃ t,(remember.code (io 0)).Runs s t 8 s.size ∧ t.heap=s.heap ∧
      t.base.extra=s.base.extra ∧ Cursor (old ∪ frame) t ps (s.reg (io 6)) := by
  let b := ((s.put (aux 0) (s.reg (io 6))).put (aux 1) (s.reg (io 5))).put (aux 2)
  let t := (b (.scalar ps.length)).put (aux 3) (.scalar 0)
  have exec : remember.exec s=some t := by
    simp [remember,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,
      Function.update_of_ne (sep _ _),num,t,b]
  refine ⟨t,(remember.sound (io 0) exec).1,rfl,?_,?_⟩
  · funext i
    change t.reg (Arena.port (Fin.natAdd 9 i))=s.reg (Arena.port (Fin.natAdd 9 i))
    simp [t,b,Store.put,Function.update_of_ne (private_aux _ _)]
  · constructor <;> simp [t,b,Store.put,Function.update,points.extend frame]

theorem reload_runs (seed : Seed U A P) (s : Buffer K)
    {a : S j} {cr own frame} (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (ready : Ready A P a cr ⟨s.base.extra,own⟩)
    (big : 256≤j) (enough : U.count a≤2^(j+1)) :
    P.assembled.Call A P.assembled.rebuild j cr s frame
      (U.rebuild a big (2^(j+1)) enough rfl) (P.assembled.load*loadSize j) (fun _ _ => True) := by
  obtain ⟨m,blank,old,x,w,setup,heap,apart,free,rows,init,pay,entries,num,
      xs,chain,nd,cover,head⟩ := seed.prepare s.base union dis ready big enough
  let b := m.extend s.extra
  have launch := P.rebuild.bank_runs s.extra setup
  rw [Store.extend_base] at launch
  have ports (i : Fin 9) : b.reg (io i)=m.reg (port i) := by
    simp [b,io,Arena.port,Store.extend]
  obtain ⟨z,read_,same,kept,cur⟩ := cursor_runs (frame:=frame) b
    (show Entries old (b.reg (io 5)) (U.scan a).ret by rw [ports];exact entries)
    (by rw [ports];exact num)
  have state : Ready A P (U.init (j+1)).ret x ⟨z.base.extra,blank⟩ := by
    rw [kept,show b.base=m from Store.base_extend ..]
    exact init
  have large := big.trans (Nat.le_succ j)
  have start := U.init_ok (j+1) large
  have scanned := U.scan_ok a big
  have length := scanned.2.2.1.trans enough
  have fresh : ∀p∈(U.scan a).ret,p∉U.lines (U.init (j+1)).ret := by simp [start.2.1]
  have room : U.count (U.init (j+1)).ret+(U.scan a).ret.length≤2^(j+1+1) := by
    rw [start.1,Nat.zero_add]
    exact length.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  let loaded := ((U.loader (j+1) large).run (U.scan a).ret (U.init (j+1)).ret scanned.1
    fresh (fun _ _ => trivial) room).1
  obtain ⟨u,data,y,k,loop,image,separate,post,first,paid⟩ := seed.replay_runs large z
    (U.scan a).ret state (same.trans heap) apart cur scanned.1 fresh room
  obtain ⟨t,release,final,preserved⟩ := dispose_runs u image free separate xs chain nd cover
    (first.trans ((ports 6).trans head))
  have go := Routine.seq_runs (io 0) launch
    (Routine.seq_runs (io 0) read_ (Routine.seq_runs (io 0) loop release))
  have room₁ := Nat.add_le_add_right (P.assembled_room j) frame.keys.card
  have room₂ := P.coexist (frame:=frame) rows
  have before : b.size≤P.assembled.room j+frame.keys.card := launch.output_size.trans room₁
  have after := loop.output_size.trans room₂
  have cost : (U.scan a).time+(U.init (j+1)).time+loaded.time≤
      (U.rebuild a big (2^(j+1)) enough rfl).time :=
    (Nat.le_add_right _ (U.space a)).trans (Nat.le_add_right ..)
  refine ⟨t,data,y,_,go.mono le_rfl ?_,final,((Finmap.disjoint_union_right ..).mp separate).2,
    ?_,P.reload_price length rows pay paid cost,trivial⟩
  · exact max_le room₁ (max_le before (max_le room₂ after))
  · rw [P.assembled_ready]
    change Ready A P loaded.ret y ⟨t.base.extra,data⟩
    rw [preserved]
    exact post

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Seed
