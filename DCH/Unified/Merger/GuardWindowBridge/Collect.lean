module

public import DCH.Unified.Merger.GuardWindowBridge.Detach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Removal
variable {s : Mem} {a : Damage} {x : Site} {w : Word} {es : List Entry}

def collect : Step 16 10 := .seq (link 4) (link 5)
def body : Step 16 10 := .seq detach collect

theorem collect_exec {u v : Option Entry}
    (p : s.reg 4 = handle u) (q : s.reg 5 = handle v) (nil : s.reg 8 = .nil)
    (raw : ∀ e ∈ v.toList ++ u.toList, Raw s.heap e)
    (ls : Saved.Listing s.heap (s.reg 6) es)
    (nd : (ids ((v.toList++u.toList)++es)).Nodup) :
    ∃ t, collect.exec s = some t ∧ t.heap.keys = s.heap.keys ∧
      (∀ i ∉ ids (v.toList++u.toList), t.heap.lookup i = s.heap.lookup i) ∧
      (∀ i, i ≠ 6 → t.reg i = s.reg i) ∧
      Saved.Listing t.heap (t.reg 6) ((v.toList++u.toList)++es) := by
  rw [List.append_assoc] at nd
  have sep := List.nodup_append.mp (show (ids v.toList ++ ids (u.toList++es)).Nodup by
    simpa only [ids,List.map_append] using nd)
  obtain ⟨b,go,keys,same,keep,tape⟩ := link_exec
    (fun e m => raw e (List.mem_append_right _ (Option.mem_toList.mpr m))) p nil ls sep.2.1
  have more (e) (m : e ∈ v) : Raw b.heap e := by
    have hit := Option.mem_toList.mpr m
    obtain ⟨r,d,lk,k⟩ := raw e (List.mem_append_left _ hit)
    exact ⟨r,d,(same _ (fun z => sep.2.2 _ (List.mem_map_of_mem hit) _
      (List.mem_map.mpr (by
        obtain ⟨y,my,eq⟩ := List.mem_map.mp z
        exact ⟨y,List.mem_append_left _ my,eq⟩)) rfl)).trans lk,k⟩
  obtain ⟨t,run,eq,out,reg,done⟩ := link_exec more ((keep 5 (by decide)).trans q)
    ((keep 8 (by decide)).trans nil) tape nd
  rw [List.append_assoc]
  refine ⟨t,by rw [collect,Step.exec,go];exact run,eq.trans keys,?_,
    fun i ne => (reg _ ne).trans (keep _ ne),done⟩
  intro i n
  simp only [ids,List.map_append,List.mem_append,not_or] at n
  exact (out _ n.1).trans (same _ n.2)

theorem footprint (a : Damage) (x : Site) :
    List.Sublist ((x.addr :: shells a x) ++ ids (emitted a x)) (block x) := by
  unfold shells emitted block pick
  cases e : x.owner with
  | none => exact List.Sublist.refl _
  | some b =>
    by_cases m : b.edge ∈ a.bridges
    · simp [Option.filter,m]
    simp [Option.filter,m,ids]

theorem step (row : Stored a s.heap (s.reg 11) x w)
    (ptr : s.reg 0 = .ptr x.addr) (nil : s.reg 8 = .nil)
    (ls : Saved.Listing s.heap (s.reg 6) es) (nd : (block x ++ ids es).Nodup) :
    ∃ t, (body.toRoutine 8).Runs s t 36 s.size ∧ t.reg 0 = w ∧
      (∀ i : Fin 16, 8 ≤ i.val → t.reg i = s.reg i) ∧
      t.heap.keys = s.heap.keys \ (shells a x).toFinset ∧
      (∀ i ∉ block x, t.heap.lookup i = s.heap.lookup i) ∧
      Saved.Listing t.heap (t.reg 6) (emitted a x ++ es) := by
  obtain ⟨b,go,c,p,q,keep,keys,same,raw⟩ := detach_exec row ptr nil (List.nodup_append.mp nd).1
  have nd' := nd.sublist ((footprint a x).append_right (ids es))
  rw [List.append_assoc] at nd'
  obtain ⟨_,unique,sep⟩ := List.nodup_append.mp nd'
  have old : Saved.Listing b.heap (b.reg 6) es := by
    rw [keep 6 (.inl rfl)]
    exact ls.change fun e m => same _ (fun k => sep _ k _
      (List.mem_append_right _ (List.mem_map_of_mem m)) rfl)
  have eq : emitted a x = ((pick a x).bind Bridge.b).toList ++
      ((pick a x).bind Bridge.a).toList := by unfold emitted;cases pick a x <;> simp [Bridge.entries]
  rw [eq] at raw
  have un : (ids (emitted a x ++ es)).Nodup := by simpa only [ids,List.map_append] using unique
  rw [eq] at un
  obtain ⟨t,run,h,out,reg,done⟩ := collect_exec p q ((keep 8 (.inr (by decide))).trans nil)
    raw old un
  have ev : body.exec s = some t := by rw [body,Step.exec,go];exact run
  rw [← eq] at done out
  refine ⟨t,(Step.sound _ _ ev).1.mono (by decide) le_rfl,(reg _ (by decide)).trans c,
    fun i hi => (reg _ (by omega)).trans (keep i (.inr hi)),h.trans keys,?_,done⟩
  intro i m
  exact (out _ (fun k => m ((footprint a x).subset (List.mem_append_right _ k)))).trans
    (same _ (fun k => m ((footprint a x).subset (List.mem_append_left _ k))))

end Removal

end DCH.Unified.Merger.GuardWindowBridge
