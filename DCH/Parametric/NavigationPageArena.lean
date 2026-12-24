module

public import DCH.Parametric.NavigationPacking
import Mathlib.Tactic

/-! Replace the ordinary directory arena tracked in the durable parent
descriptor. Both the old binary forks and all old packing temporaries
are physically released before packing starts. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationPageArena
open PointerMachine HeapFrame Arena BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Ref Kept)
open PagePackMachine (Forest)
open NavigationRetirement (Owned)
open NavigationCommit (core ParentTip higher)
open scoped Classical

abbrev Mem := NavigationCommit.Mem
abbrev Code := Script 47 6
def select : Code := ops [.read 45 3 46,.read 46 5 20,.assignment (.clear 23)]
def record : Code := ops [.write 46 5 20]
def program := Routine.seq 0 (select.code 0) (.seq 0 ((Arena.sweep 20 4).bank 23)
  (.seq 0 (NavigationPacking.program.bank 23) (record.code 0)))

theorem flat (h : Rows 6) (r d a : ℕ) (old : List ℕ) :
    core h r d a old=Arena.clearedRows (Arena.project h) (r::d::a::old) := by
  apply Finmap.ext_lookup;intro i
  simp only [core,NavigationRenewal.sourceRows,Arena.clearedRows_lookup,List.mem_cons,List.not_mem_nil,or_false]
  split <;> split <;> simp_all

theorem renew_runs {α : Type} (addr : α→ℕ) (s : Mem) (fallback : RecordKeys.Item α) (xs : List (RecordKeys.Item α))
    (arity r d a : ℕ) (old prev : List ℕ) {i w}
    (receipt : Owned s.heap d prev) (durable : d∉prev)
    (page : ∃ row,s.heap.lookup r=some row ∧ row 3=.ptr d) (dest : s.reg 45=.ptr r)
    (live : (r::d::a::old).toFinset⊆(Arena.clearedRows s.heap prev).keys)
    (fb : Ref addr (core (Arena.clearedRows s.heap prev) r d a old) (.tip fallback) i)
    (stream : Forest addr (core (Arena.clearedRows s.heap prev) r d a old) w (xs.map RecordKeys.Page.tip))
    (ptr : s.reg 17=w) (whenEmpty : xs=[] → s.reg 14=.ptr i) :
    ∃ t rows desc,program.Runs s t (4*prev.length+18*(600*xs.length+14)+12) (max (s.size-prev.length+1+12*xs.length) s.size) ∧
      t.reg 0=.ptr desc ∧ t.reg 45=.ptr r ∧ t.reg 40=s.reg 40 ∧
      Ref addr (core t.heap r d a old) (RecordKeys.Store.pack fallback xs arity).ret.dir desc ∧ Owned t.heap d rows ∧
      rows.toFinset=t.heap.keys\(Arena.clearedRows s.heap prev).keys ∧ rows.length≤1+12*xs.length ∧
      t.size+prev.length=s.size+rows.length ∧
      (∀j v,j≠d → (Arena.clearedRows s.heap prev).lookup j=some v → t.heap.lookup j=some v) ∧
      (∀v,(Arena.clearedRows s.heap prev).lookup d=some v → ∃ q,t.heap.lookup d=some q ∧
        Arena.dataFields (F:=4) q=Arena.dataFields (F:=4) v ∧ q 4=v 4) ∧
      Arena.clearedRows (Arena.project t.heap) rows=Arena.project (F:=4) (Arena.clearedRows s.heap prev) := by
  let h₀ := Arena.clearedRows s.heap prev
  obtain ⟨page,rd,link⟩ := page
  obtain ⟨hdr,hd,front_⟩ := receipt.head
  let b := ((s.put 46 (.ptr d)).put 20 (front prev .nil)).put 23 .nil
  have entry : select.exec s=some b := by simp [select,ops,Script.exec,Atom.exec,Assignment.eval,b,dest,rd,link,Store.put,Function.update,hd,front_]
  obtain ⟨m,sweep,clean,nil_,nul,pass⟩ := Arena.Managed.sweep (s:=b.base (K:=23) (R:=24)) receipt.managed rfl rfl
  let v := m.extend (b.extra (K:=23) (R:=24))
  have clean' : v.heap=h₀ := clean
  have sr := (Arena.sweep 20 4).bank_runs (b.extra (K:=23) (R:=24)) sweep
  rw [Store.extend_base] at sr
  have regs (j : Fin 20) : v.reg (Fin.castAdd 23 (port j))=b.reg (Fin.castAdd 23 (port j)) := by
    simp only [v,PointerMachine.Store.extend,Fin.addCases_left];exact pass j
  let hidden := r::d::a::old
  have edge : core h₀ r d a old=Arena.clearedRows (Arena.project v.heap) hidden := by rw [clean'];exact flat ..
  let part := v.base (R:=24) (K:=23)
  have ls : hidden.toFinset⊆part.heap.keys := clean' ▸ live
  obtain ⟨p,rows,dd,pack,ret,ref,owned,keys,head,back,ps⟩ := NavigationPacking.pack_runs addr part fallback xs arity hidden ls
    (edge ▸ fb) (edge ▸ stream) ((regs 17).trans ptr) (fun z => (regs 14).trans (whenEmpty z)) nil_ nul
  let c := p.extend (v.extra (R:=24) (K:=23))
  have actual := NavigationPacking.program.bank_runs (v.extra (R:=24) (K:=23)) pack
  change (NavigationPacking.program.bank 23).Runs ((v.base (K:=23)).extend (v.extra (R:=24) (K:=23))) c _ _ at actual
  rw [Store.extend_base] at actual
  have hrow : h₀.lookup d=some hdr := by simp only [h₀,Arena.clearedRows_lookup,ite_eq_right durable,hd]
  have before : c.heap.lookup d=some hdr := back d hdr (clean' ▸ hrow)
  let changed := Function.update hdr 5 (front rows .nil)
  let t : Mem := ⟨c.reg,c.heap.insert d changed⟩
  have patch : record.exec c=some t := by simp [record,ops,Script.exec,Atom.exec,show c.reg 46=.ptr d from rfl,
    show c.reg 20=front rows .nil from head,before,t,changed]
  have outDesc : t.heap.lookup d=some changed := Finmap.lookup_insert _
  have elsewhere {j} (ne : j≠d) : t.heap.lookup j=c.heap.lookup j := Finmap.lookup_insert_of_ne _ ne
  have ck : c.heap.keys=t.heap.keys := by
    ext j;by_cases eq : j=d
    · subst j;simp [Finmap.mem_keys,Finmap.mem_of_lookup_eq_some before,Finmap.mem_of_lookup_eq_some outDesc]
    · simp only [Finmap.mem_keys,← Finmap.lookup_isSome,elsewhere eq]
  have dk : d∈part.heap.keys := Finmap.mem_of_lookup_eq_some (clean' ▸ hrow)
  have free {j} (mem : j∈rows) : j∉part.heap.keys := (Finset.mem_sdiff.mp (keys ▸ List.mem_toFinset.mpr mem)).2
  have region : Owned t.heap d rows := ⟨NavigationRetirement.Managed.move owned (fun j mem => elsewhere (fun eq => free mem (eq ▸ dk))),
    changed,outDesc,Function.update_self ..⟩
  have fields : Arena.dataFields (F:=4) changed=Arena.dataFields (F:=4) hdr := by funext j;fin_cases j <;> rfl
  have projection : Arena.project t.heap=Arena.project (F:=4) c.heap := by
    apply Finmap.ext_lookup;intro j;by_cases eq : j=d
    · subst j;simp only [Arena.project_lookup,outDesc,before,Option.map_some,fields]
    · simp only [Arena.project_lookup,elsewhere eq]
  have frame (j row) (ne : j≠d) (hit : h₀.lookup j=some row) : t.heap.lookup j=some row :=
    (elsewhere ne).trans (back j row (clean' ▸ hit))
  have restore : Arena.clearedRows (Arena.project t.heap) rows=Arena.project (F:=4) h₀ := by
    rw [projection];apply Finmap.ext_lookup;intro j;rw [Arena.clearedRows_lookup,Arena.project_lookup,Arena.project_lookup]
    by_cases mem : j∈rows
    · have miss : h₀.lookup j=none := Finmap.lookup_eq_none.mpr (fun h => free mem (clean' ▸ Finmap.mem_keys.mpr h))
      simp [miss,mem]
    · rw [ite_eq_right mem]
      cases rd : h₀.lookup j with
      | some z => rw [show c.heap.lookup j=some z from back _ _ (clean' ▸ rd)]
      | none =>
        have none_ : j∉part.heap.keys := fun h => Finmap.lookup_eq_none.mp rd (Finmap.mem_keys.mp (clean' ▸ h))
        have absent : j∉c.heap.keys := fun h => mem (List.mem_toFinset.mp (keys ▸ Finset.mem_sdiff.mpr ⟨h,none_⟩))
        rw [Finmap.lookup_eq_none.mpr (fun h => absent (Finmap.mem_keys.mpr h))]
  have fresh_ : rows.toFinset=t.heap.keys\h₀.keys := by rw [←ck,←clean'];exact keys
  have initialSize : v.size+prev.length=s.size := by
    change v.heap.keys.card+_=s.heap.keys.card
    rw [clean',NavigationProtectedRefresh.cleared_keys,Finset.card_sdiff_of_subset receipt.managed.live,List.toFinset_card_of_nodup receipt.managed.nodup]
    have cap := Finset.card_le_card receipt.managed.live;rw [List.toFinset_card_of_nodup receipt.managed.nodup] at cap;omega
  have incl : part.heap.keys⊆c.heap.keys := by
    intro j mem;obtain ⟨row,hit⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    exact Finmap.mem_of_lookup_eq_some (back _ _ hit)
  have size : t.size=v.size+rows.length := by
    change t.heap.keys.card=part.heap.keys.card+rows.length
    change rows.toFinset=c.heap.keys\part.heap.keys at keys
    rw [←ck,← List.toFinset_card_of_nodup owned.nodup,keys,Finset.card_sdiff_of_subset incl]
    have := Finset.card_le_card incl;omega
  have pc : c.size=t.size := congrArg Finset.card ck
  have built : c.size≤v.size+1+12*xs.length := ps
  have combine := Routine.seq_runs 0 (select.sound 0 entry).1 (Routine.seq_runs 0 sr (Routine.seq_runs 0 actual (record.sound 0 patch).1))
  refine ⟨t,rows,dd,combine.mono ?_ ?_,ret,dest,rfl,?_,region,fresh_,?_,?_,frame,?_,restore⟩
  · change 6+1+(4*prev.length+1+1+(18*(600*xs.length+14)+1+2))≤4*prev.length+18*(600*xs.length+14)+12;omega
  · change max s.size (max s.size (max (v.size+1+12*xs.length) c.size))≤max (s.size-prev.length+1+12*xs.length) s.size;omega
  · rw [flat,projection];exact ref
  · omega
  · omega
  · intro z hit;rw [hrow] at hit;obtain rfl := Option.some.inj hit;exact ⟨_,outDesc,fields,rfl⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationPageArena
