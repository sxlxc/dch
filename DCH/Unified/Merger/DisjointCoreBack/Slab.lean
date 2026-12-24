module
public import DCH.Unified.Merger.DisjointCoreBack.CutRun
public import DCH.Unified.Merger.DisjointCoreBack.CutPreserve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate InitLane SymbolicCreate
namespace Slab

structure Plan where
  vs : List Loc
  w : Renew.Window
  old : List ℕ
  hook : Hook
  after_ : Word
  d : Fin CreateRegs → Word

def Plan.stop (p : Plan) := (p.vs.map Loc.addr).getLast?
def Plan.regs (p : Plan) : Fin 16 → Word :=
  ![front p.old,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,optPtr p.stop,p.after_,.nil,.nil,.nil]
def Plan.args (p : Plan) := (Banks.store p.regs (inputs p.vs p.d p.hook) ∅).reg
def Plan.cost (p : Plan) := (5*p.old.length + 13*p.vs.length + 10) + 36*(1+3*p.old.length)+3+1+clock p.w p.vs.length+3
def Plan.space (p : Plan) := 2*p.w.size+2*p.vs.length
def Plan.slice (p : Plan) (h : Heap) := updField h p.stop 1 .nil

structure Ready (p : Plan) (h f : Heap) : Prop where
  retire : ∃ b g cs, Split h b g ∧ cs.map Cut.addr = p.old ∧
    Inventory b (cs.flatMap Cut.ids) ∧ Cuts.linked b cs .nil ∧ Cuts.Definitions b cs ∧ Renew.Ready ⟨p.d,p.slice g⟩ p.w f
  src : Source p.vs p.w f
  root : p.hook.root ∈ f.keys
  pre : Live f p.hook.pre
  post : Live f p.hook.post
  last : Live f p.stop
  pool : ∃ t, p.w.InPool t
  marks : MarksReady f p.old p.vs p.w.result.2

def cutOff : TieBookWrapper.Code :=
  .seq 8 (.seq 8 (rCopy 0 5) (rConst 1 4))
    (.seq 8 tagSweep (.seq 8 clearSweep
      (.seq 8 ((cutDestructor 5).code.bank 8) (poke 11 1 8))))

abbrev Width := 16 + (((CreateRegs + 16)+32)+16)
def routine (j : Fin 10) : Routine Width 10 :=
  .seq (Fin.castAdd _ 8) (rCopy (Banks.right 16 _ (Fin.castAdd 16 (Fin.castAdd 32
    (Banks.right CreateRegs 16 0)))) (Fin.castAdd _ 6))
    (.seq (Fin.castAdd _ 8) (Banks.join cutOff (run j) (Banks.right _ 16 8)) ((poke 11 1 12).bank _))

structure Result (p : Plan) (j : Fin 10) (f h : Heap) : Prop where
  output : ∃ g, Published p.old p.vs p.w j p.hook f g ∧ h = updField g p.stop 1 p.after_
  sound : ∀ᶠ t in PerturbCmp.levels, p.w.Sound t

variable {p : Plan} {h f : Heap}

theorem Published.more {old vs w j e g} (a : Published old vs w j e f g) : f.keys ⊆ g.keys := by
  obtain ⟨b,cs,ws,_,_,_,_,_,rfl⟩ := a.parts
  unfold Hook.result
  simp only [updField_keys,Hook.keys,Mark.sameKeys,Finmap.keys_union,clear_keys]
  exact Finset.subset_union_right

private theorem clear_slice (g : Heap) (old : List ℕ) (vs : List Loc) (stop : Option ℕ) :
    updField (clearRetired g old vs) stop 1 .nil =
      clearRetired (updField g stop 1 .nil) old vs := by
  apply Finmap.ext_lookup
  intro i
  cases stop with
  | none => rfl
  | some k =>
    by_cases eq : i = k
    · subst k
      rw [clearRetired_lookup]
      cases rd : g.lookup i with
      | none => simp [updField,rd,clearRetired_lookup]
      | some r =>
        by_cases m : i ∈ vs.map Loc.addr
        · have hit : (clearRetired g old vs).lookup i = some (Function.update r 7 (clearWord old (r 7))) := by
            simp [clearRetired_lookup,rd,m]
          rw [updField_lookup_self _ _ hit,updField_lookup_self _ _ rd]
          simp only [Option.map_some,ite_eq_left m,Function.update_of_ne (by decide : (7 : Fin 10) ≠ 1)]
          exact congrArg some (Function.update_comm (by decide : (7 : Fin 10) ≠ 1) _ _ _)
        rw [updField_lookup_self _ _ ((clear_away m).trans rd),updField_lookup_self _ _ rd]
        simp [m]
    have off : some k ≠ some i := fun e => eq (Option.some.inj e).symm
    rw [updField_lookup_ne _ _ off,clearRetired_lookup,clearRetired_lookup,updField_lookup_ne _ _ off]

theorem routine_runs (j : Fin 10) (a : Ready p h f) :
    ∃ t, (routine j).Runs ⟨p.args,h⟩ t p.cost (h.keys.card+p.space) ∧ Result p j f t.heap := by
  obtain ⟨b,g,cs,sp,keys,inv,path,pts,ready⟩ := a.retire
  obtain ⟨pool,inside⟩ := a.pool
  obtain ⟨tmp,eq,sep,_,_⟩ := ready.scratch
  change p.slice g = tmp ∪ f at eq
  have sub : HeapSub f (p.slice g) := by rw [eq]; exact fun _ _ => TieBookWrapper.rightRead sep
  have live : ∀ v ∈ p.vs, v.addr ∈ g := by
    intro v mv
    rw [← Finmap.mem_keys,← updField_keys g p.stop 1 .nil]
    exact Finmap.mem_keys.mpr (by
      obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (path_live a.src.lane v mv)
      exact Finmap.mem_of_lookup_eq_some (sub _ _ rd))
  have oldLive : ∀ i ∈ p.old, i ∈ b := by
    intro i mi
    rw [← Finmap.mem_keys,inv.keys,List.mem_toFinset]
    exact (Cut.addr_sub _).subset (keys.symm ▸ mi)
  let s : Mem := ⟨Function.update p.regs 6 (first p.vs),h⟩
  let start := (s.put 5 (front p.old)).put 4 (.scalar 1)
  have begin_ : (Routine.seq 8 (rCopy 0 5) (rConst 1 4)).Runs s start 3 s.size := by
    have go := Routine.seq_runs (8 : Fin 16) (rCopy_runs s 0 5) (rConst_runs (s.put 5 (front p.old)) 1 4)
    exact go.mono le_rfl (max_le le_rfl le_rfl)
  have track : Mark.track start.heap cs := by
    change Mark.track h cs
    rw [sp.eq]
    exact tag_track path (fun _ _ => TieBookWrapper.leftRead)
  have firstCut : start.reg 5 = Mark.frontCut cs := by
    change front p.old = Mark.frontCut cs
    rw [← keys]
    rfl
  obtain ⟨u,tag,hu,ku⟩ := tagSweep_runs track firstCut rfl rfl
  change u.heap = tagRetired h (cs.map Cut.addr) at hu
  rw [keys,sp.eq,tag_union oldLive] at hu
  let retired := tagRetired b p.old
  have taggedSep : retired.Disjoint g := by
    intro i m n
    exact sp.sep i (by rwa [← Finmap.mem_keys,tag_keys,Finmap.mem_keys] at m) n
  have atLane (v : Loc) (mv : v ∈ p.vs) (r : Row) (rd : f.lookup v.addr = some r) :
      ∃ q, u.heap.lookup v.addr = some q ∧
        (p.stop ≠ some v.addr → q 1 = r 1) ∧ q 7 = r 7 := by
    have off : v.addr ∉ retired := fun m => taggedSep _ m (live v mv)
    have read := sub _ _ rd
    change (updField g p.stop 1 .nil).lookup v.addr = some r at read
    by_cases e : p.stop = some v.addr
    · obtain ⟨q,hq⟩ := Finmap.mem_iff.mp (live v mv)
      rw [e,updField_lookup_self _ _ hq] at read
      have same := (Option.some.inj read).symm
      refine ⟨q,?_,fun ne => (ne e).elim,?_⟩
      · rw [hu,Finmap.lookup_union_right off,hq]
      rw [same]
      exact (Function.update_of_ne (by decide : (7 : Fin 10) ≠ 1) ..).symm
    rw [updField_lookup_ne _ _ e] at read
    exact ⟨r,by rw [hu,Finmap.lookup_union_right off,read],fun _ => rfl,rfl⟩
  have lanePath : LanePrefix u.heap p.vs :=
    path_prefix a.src.lane (fun v mv r rd => by
      obtain ⟨q,hq,e,_⟩ := atLane v mv r rd
      exact ⟨q,hq,e⟩) (path_nodup a.src.lane)
  have marks : MarkTargets u.heap p.old p.vs := by
    intro v mv q hq
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (path_live a.src.lane v mv)
    obtain ⟨z,hz,_,same⟩ := atLane v mv r rd
    obtain rfl := Option.some.inj (hq.symm.trans hz)
    rcases a.marks v mv r rd with nil | ⟨i,ptr,old | ⟨⟨w,hw,new⟩,_⟩⟩
    · exact .inl (same.trans nil)
    · obtain ⟨w,hw⟩ := Finmap.mem_iff.mp (oldLive i old)
      refine .inr ⟨i,Function.update w 3 (.scalar 1),same.trans ptr,?_,⟨fun _ => old,fun _ => Function.update_self ..⟩⟩
      have owned : i ∈ retired := by
        change i ∈ tagRetired b p.old
        rw [← Finmap.mem_keys,tag_keys,Finmap.mem_keys]
        exact oldLive _ old
      rw [hu,Finmap.lookup_union_left owned]
      simp [retired,tagRetired_lookup,hw,old]
    have retained : i ∈ g := by
      have m := Finmap.mem_of_lookup_eq_some (sub _ _ hw)
      rwa [← Finmap.mem_keys,Plan.slice,updField_keys,Finmap.mem_keys] at m
    have off : i ∉ p.old := fun e => sp.sep _ (oldLive _ e) retained
    obtain ⟨z,hz⟩ := Finmap.mem_iff.mp retained
    have active : z 3 ≠ .scalar 1 := by
      apply mt _ new
      intro e
      have read := sub _ _ hw
      change (updField g p.stop 1 .nil).lookup i = some w at read
      by_cases stop : p.stop = some i
      · rw [stop,updField_lookup_self _ _ hz] at read
        rw [← Option.some.inj read,Function.update_of_ne (by decide : (3 : Fin 10) ≠ 1),e]
      · rw [updField_lookup_ne _ _ stop,hz] at read
        rw [← Option.some.inj read,e]
    refine .inr ⟨i,z,same.trans ptr,?_,iff_of_false active off⟩
    rw [hu,Finmap.lookup_union_right (fun m => taggedSep _ m retained),hz]
  obtain ⟨v,wipe,hv,kv⟩ := clearSweep_runs lanePath marks (path_nodup a.src.lane)
    (ku 6 (by decide)) (ku 11 (by decide)) (ku 8 (by decide)) (ku 4 (by decide))
  rw [hu,clear_union taggedSep live] at hv
  let cleared := clearRetired g p.old p.vs
  have dis : retired.Disjoint cleared := fun i m n =>
    taggedSep i m (by rwa [← Finmap.mem_keys,clear_keys,Finmap.mem_keys] at n)
  have inv' : Inventory retired (cs.flatMap Cut.ids) :=
    Inventory.from_keys ((tag_keys ..).trans inv.keys) inv.simple
  have own := (linked_tagged path (by rw [keys])).owns 5 (fun _ _ _ => ⟨rfl,rfl,rfl⟩)
    (by rw [← keys]; exact retired_defs inv pts) (fun _ _ => id) inv'
  rw [keys] at own
  have cur : v.reg 0 = front p.old := (kv 0 (by decide) (by decide) (by decide)).trans (ku 0 (by decide))
  obtain ⟨y,one,heap⟩ := (cutDestructor 5).sound (v.base (K:=8)) (cur.symm ▸ own) hv dis
  have go := (cutDestructor 5).code.bank_runs (v.extra (K:=8)) one
  have rate : (cutDestructor 5).rate = 36 := rfl
  have len : cs.length = p.old.length := by rw [← keys,List.length_map]
  rw [Store.extend_base,inv'.count,Cut.count,len,rate] at go
  let z := y.extend (v.extra (K:=8))
  have hp : z.heap = cleared := heap
  have nil : z.reg 8 = .nil := (kv 8 (by decide) (by decide) (by decide)).trans (ku 8 (by decide))
  have last : z.reg 11 = optPtr p.stop := (kv 11 (by decide) (by decide) (by decide)).trans (ku 11 (by decide))
  have after_ : z.reg 12 = p.after_ := (kv 12 (by decide) (by decide) (by decide)).trans (ku 12 (by decide))
  have subKeys : f.keys ⊆ g.keys := by
    have keys' := congrArg Finmap.keys eq
    rw [Plan.slice,updField_keys,Finmap.keys_union] at keys'
    rw [keys']; exact Finset.subset_union_right
  have stop := poke_runs 1 last nil nil (fun i m => by rw [hp,clear_keys];exact subKeys (a.last i m))
  have clearedSlice : updField z.heap p.stop 1 .nil = clearRetired (p.slice g) p.old p.vs := by
    rw [hp,show cleared = clearRetired g p.old p.vs from rfl,clear_slice,Plan.slice]
  rw [clearedSlice] at stop
  have countU : u.size = s.size := by
    change u.heap.keys.card = h.keys.card
    rw [hu,Finmap.keys_union,tag_keys,sp.eq,Finmap.keys_union]
  have countV : v.size = s.size := by
    change v.heap.keys.card = h.keys.card
    rw [hv,Finmap.keys_union,tag_keys,clear_keys,sp.eq,Finmap.keys_union]
  have countZ : z.size ≤ s.size := go.output_size.trans countV.le
  rw [len] at tag
  have first_ : cutOff.Runs s ⟨z.reg,clearRetired (p.slice g) p.old p.vs⟩
      ((5*p.old.length+13*p.vs.length+8)+36*(1+3*p.old.length)+3) h.keys.card := by
    have run := Routine.seq_runs (8 : Fin 16) begin_ (Routine.seq_runs 8 tag
      (Routine.seq_runs 8 wipe (Routine.seq_runs 8 go stop)))
    refine run.mono ?_ ?_
    · omega
    · change max s.size (max s.size (max u.size (max v.size z.size))) ≤ s.size
      simp [countU,countV,countZ]
  have src : Source p.vs p.w (clearRetired f p.old p.vs) :=
    ⟨path_move read_clear a.src.lane,a.src.simple,a.src.caches,a.src.order⟩
  obtain ⟨u,run,out⟩ := run_runs (e:=p.hook) j (ready_clear ready (path_live a.src.lane)) src
    (by simpa only [clear_keys] using a.root)
    (by simpa [Live] using a.pre) (by simpa [Live] using a.post)
  have firstTwo := Banks.runs (Banks.right _ 16 8) first_ run
  have restore := poke_runs (s:=⟨z.reg,u.heap⟩) (src:=11) (dst:=12) 1 last nil after_
    (fun i m => out.more (a.last i m))
  have final := (poke 11 1 12).bank_runs u.reg restore
  have initial := rCopy_runs (⟨p.args,h⟩ : Store Width 10)
    (Banks.right 16 _ (Fin.castAdd 16 (Fin.castAdd 32 (Banks.right CreateRegs 16 0)))) (Fin.castAdd _ 6)
  have input : (⟨p.args,h⟩ : Store Width 10).put (Fin.castAdd _ 6)
      ((⟨p.args,h⟩ : Store Width 10).reg
        (Banks.right 16 _ (Fin.castAdd 16 (Fin.castAdd 32 (Banks.right CreateRegs 16 0))))) =
      Banks.store s.reg (inputs p.vs p.d p.hook) h := by
    change (Banks.store p.regs (inputs p.vs p.d p.hook) h).put (Fin.castAdd _ 6)
      ((Banks.store p.regs (inputs p.vs p.d p.hook) h).reg
        (Banks.right 16 _ (Fin.castAdd 16 (Fin.castAdd 32 (Banks.right CreateRegs 16 0))))) = _
    rw [Banks.right_reg]
    have value : (inputs p.vs p.d p.hook)
        (Fin.castAdd 16 (Fin.castAdd 32 (Banks.right CreateRegs 16 0))) = first p.vs := by
      simp [inputs,Slab.start]
    rw [value]
    exact Banks.put_left ..
  rw [input] at initial
  have sz := run.output_size
  have le : g.keys.card ≤ h.keys.card := by rw [sp.size];omega
  rw [clear_keys,Plan.slice,updField_keys] at sz firstTwo
  refine ⟨_,(Routine.seq_runs _ initial (Routine.seq_runs (Fin.castAdd _ 8) firstTwo final)).mono
    (by unfold Plan.cost; omega) ?_,⟨_,out,rfl⟩,Renew.Window.sound inside⟩
  change max h.keys.card (max (max _ _) u.size) ≤ _
  unfold Plan.space
  omega

end Slab

end DCH.Unified.Merger.DisjointCoreBack
