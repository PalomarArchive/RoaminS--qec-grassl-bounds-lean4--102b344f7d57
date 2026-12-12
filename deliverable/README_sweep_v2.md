# QEC v2 • 2026-12-12

Le fichier grassl_updates_v2.csv est la liste des modifications proposées pour la [table binaire de Grassl](https://www.codetables.de/QECC/Tables_color.php?q=4&n0=1&n1=256&k0=0&k1=256). Une ligne correspond à une unique cellule. Les dimensions sont exprimées en qubits logiques. La colonne d_upper_new est le plus petit majorant déduit des certificats fournis. Le théorème associé exclut la distance d_upper_new + 1 ou davantage.

Le JSON dual_v2 contient les coefficients C et Y, le majorant technique L, la longueur n, la dimension seuil k et la distance exclue d. Toute dimension supérieure à ce seuil est couverte par le même certificat, car C est non négatif. Pour retrouver le certificat d'une ligne, sélectionner la longueur indiquée par la méthode, la distance exclue et le seuil maximal admissible inférieur ou égal au k de la ligne. Les indices commencent à zéro. Les suites sont complétées par zéro.

## Relecture locale

Depuis la racine du dossier, avec Python 3.10+ et la bibliothèque standard, exécuter

```sh
python3 -B deliverable/verify_v2.py
python3 -B logs/static_sweep_v2.py
```

Le premier programme vérifie les transformées par deux algorithmes entiers, rejette cinq corruptions par certificat et relie le CSV à la table figée et aux théorèmes. Le second contrôle les modules, les configurations et la concordance des coefficients Lean. Les sources de preuve, les énoncés et la configuration du comparateur sont sous v2/lean_project. La preuve papier est work_notes/PROOF_v2_sweep.md.

Les expériences numériques archivées dans logs/search_v2 ont servi à proposer des entiers. Elles ne sont nécessaires à aucun contrôle de preuve. Pour une reproduction de la recherche dans une copie vierge, leur répertoire de travail d'origine était v2/logs, puis elles ont été déplacées avant la certification pour garder les entrées Colab minimales. Les scripts de recherche et d'assemblage sont en création exclusive. Ne pas les relancer sur les livrables existants.

Les quatre grandes anomalies de monotonie sont identifiées dans le rapport. Les valeurs d_lower_grassl sont citées, sans revendication de construction. Aucune soumission. ACCEPTÉ ≠ GO.
